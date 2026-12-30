module

public import Millipede.Compile.LowerSimWideBin

/-!
# Proofs of the simulation of values

A term that computes a value runs code that changes only temporaries, then code that stores
the value at the destination, which `Before.stores` follows.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
  {fst : Flat.State width.bits} {v : Val} {s : Scalar} {a : Atom}

/-! ## Monadic unpacking and allocator growth -/

/-- A successful monadic bind in `M` yields an intermediate value, allocator state, and proofs for
both steps. -/
private theorem valBind_ok {α β : Type} {step : M α} {cont : α → M β} {before after : Alloc}
    {result : β} (h : (step >>= cont) before = .ok (result, after)) :
    ∃ value mid, step before = .ok (value, mid) ∧ cont value mid = .ok (result, after) :=
  M.bind_ok.1 h

/-- A successful `freshSlot` bind passes `before.nextSlot` and the incremented allocator to the
continuation. -/
private theorem valFresh_bind_ok {α : Type} {cont : Nat → M α} {before after : Alloc} {result : α}
    (h : (freshSlot >>= cont) before = .ok (result, after)) :
    cont before.nextSlot { before with nextSlot := before.nextSlot + 1 } = .ok (result, after) := by
  obtain ⟨slot, mid, hstep⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hstep.1
  exact hstep.2

/-- A successful `Except.bind` yields an intermediate value and proofs for both steps. -/
private theorem valExBind_ok {ε α β : Type} {step : Except ε α} {cont : α → Except ε β} {result : β}
    (h : (step >>= cont) = .ok result) : ∃ value, step = .ok value ∧ cont value = .ok result :=
  except_bind_ok.1 h

/-- Lowering `atomSrc` grows the allocator monotonically. -/
private theorem valGrows_atomSrc {sc : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Src × Ty} (h : atomSrc sc atom before = .ok (res, after)) :
    Alloc.Grows before after :=
  grows_atomSrc sc atom before res after h

/-- Lowering `atomOperand` grows the allocator monotonically. -/
private theorem valGrows_atomOperand {sc : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Flat.Operand} (h : atomOperand sc atom before = .ok (res, after)) :
    Alloc.Grows before after :=
  grows_atomOperand sc atom before res after h

/-- Lowering `atomWide` grows the allocator monotonically. -/
private theorem valGrows_atomWide {sc : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Flat.Operand × Flat.Operand}
    (h : atomWide sc atom before = .ok (res, after)) : Alloc.Grows before after :=
  grows_atomWide sc atom before res after h

/-- Outcome of `copy_stored` bundled by name. This is proof-only evidence. -/
private structure CopyStoredOut {w : Width} (ctx : Flat.Ctx w.bits)
    (homeOf : Path → Option PathHome) (mid after : Alloc) (ty : Ty) (val : Val) (dest : Dest)
    (code : Flat.Stmt) (fst₁ fst₂ : Flat.State w.bits) (charged : Nat) : Prop where
  /-- the word-loop charge stays within the allocator's work growth -/
  workLe : mid.work + charged ≤ after.work
  /-- the copy code reaches `fst₂` with `charged` extra cost -/
  reach : Reaches ctx code fst₁ { fst₂ with cost := fst₂.cost + charged }
  /-- the destination holds `val` -/
  stored : Stored homeOf mid ty val fst₁ fst₂ dest

/-- Inputs for `copy_stored_out`. This is data. -/
private structure CopyStoredReq (w : Width) where
  /-- the Flat execution context -/
  ctx : Flat.Ctx w.bits
  /-- the enclosing path-home map -/
  homeOf : Path → Option PathHome
  /-- allocator state before `copy` -/
  mid : Alloc
  /-- allocator state after `copy` -/
  after : Alloc
  /-- type of the copied value -/
  ty : Ty
  /-- Core value being copied -/
  val : Val
  /-- source descriptor -/
  src : Src
  /-- destination descriptor -/
  dest : Dest
  /-- lowered copy statement -/
  code : Flat.Stmt
  /-- starting Flat state -/
  fst₁ : Flat.State w.bits

/-- `copy_stored` produces a named `CopyStoredOut` bundle. -/
private theorem copy_stored_out {w : Width} (req : CopyStoredReq w)
    (ready : CopyReady req.homeOf req.mid req.mid req.fst₁ req.ty req.val req.src req.dest)
    (hCopy : copy w req.ty req.src req.dest req.mid = .ok (req.code, req.after)) :
    ∃ fst₂ charged,
      CopyStoredOut req.ctx req.homeOf req.mid req.after req.ty req.val req.dest req.code req.fst₁
        fst₂ charged := by
  obtain ⟨fst₂, charged, hRes⟩ := copy_stored (ctx := req.ctx) ready hCopy
  obtain ⟨le, reach, stored⟩ := hRes
  exact ⟨fst₂, charged, le, reach, stored⟩

/-- Outcome of `atomOperand_word` bundled by name. This is proof-only evidence. -/
private structure WordEvalOut {w : Width} (run : Run w) (alloc : Alloc) (code : Flat.Stmt)
    (op : Flat.Operand) (sc : Scalar) (n : Nat) (fst fst' : Flat.State w.bits) : Prop where
  /-- the operand code reaches `fst'` -/
  reach : Reaches run.flat code fst fst'
  /-- only temporaries above `alloc` changed -/
  fresh : OnlyFresh alloc fst fst'
  /-- the operand holds the scalar's word -/
  word : op.eval fst'.frame = BitVec.ofNat w.bits (sc.word w n)

/-- Inputs for evaluating an atom to a single operand or a wide pair. This is data. -/
private structure AtomEvalReq (w : Width) where
  /-- the enclosing function run -/
  run : Run w
  /-- the lowering scope -/
  scope : Scope
  /-- allocator state before lowering the atom -/
  before : Alloc
  /-- allocator state after lowering the atom -/
  after : Alloc
  /-- Core state at evaluation -/
  st : State
  /-- Flat state at evaluation -/
  fst : Flat.State w.bits
  /-- the Core atom being lowered -/
  atom : Atom
  /-- scalar type of the atom -/
  scTy : Scalar
  /-- numeric value of the atom -/
  val : Nat

/-- `atomOperand_word` produces a named `WordEvalOut` bundle. -/
private theorem atomOperand_word_out {w : Width} {req : AtomEvalReq w}
    {res : Flat.Stmt × Flat.Operand} (inv : Inv req.run req.scope req.before req.st req.fst)
    (lowered : atomOperand req.scope req.atom req.before = .ok (res, req.after))
    (value : req.atom.eval w req.st.cells = some (.scalar req.scTy req.val)) :
    ∃ fst', WordEvalOut req.run req.before res.1 res.2 req.scTy req.val req.fst fst' := by
  obtain ⟨fuel, fst', rest⟩ := atomOperand_word inv lowered value
  obtain ⟨exec, fresh, word⟩ := rest
  exact ⟨fst', ⟨fuel, exec⟩, fresh, word⟩

/-- Outcome of `atomWide_word` bundled by name. This is proof-only evidence. -/
private structure WideEvalOut {w : Width} (run : Run w) (alloc : Alloc) (code : Flat.Stmt)
    (lo hi : Flat.Operand) (n : Nat) (fst fst' : Flat.State w.bits) : Prop where
  /-- the wide atom code reaches `fst'` -/
  reach : Reaches run.flat code fst fst'
  /-- only temporaries above `alloc` changed -/
  fresh : OnlyFresh alloc fst fst'
  /-- the low operand holds the low word -/
  lo : lo.eval fst'.frame = BitVec.ofNat w.bits (n % 2 ^ w.bits)
  /-- the high operand holds the high word -/
  hi : hi.eval fst'.frame = BitVec.ofNat w.bits (n / 2 ^ w.bits)

/-- `atomWide_word` produces a named `WideEvalOut` bundle on 32-bit targets. -/
private theorem atomWide_word_out {req : AtomEvalReq .w32}
    {res : Flat.Stmt × Flat.Operand × Flat.Operand}
    (inv : Inv req.run req.scope req.before req.st req.fst)
    (lowered : atomWide req.scope req.atom req.before = .ok (res, req.after))
    (value : req.atom.eval .w32 req.st.cells = some (.scalar req.scTy req.val))
    (wide : Width.w32.bytes < req.scTy.bytes .w32) :
    ∃ fst', WideEvalOut req.run req.before res.1 res.2.1 res.2.2 req.val req.fst fst' := by
  obtain ⟨fst', hOut⟩ := atomWide_word inv lowered value wide
  revert hOut
  simp only [and_imp]
  intro reach fresh lo hi
  exact ⟨fst', reach, fresh, lo, hi⟩

/-! ## A term that stores a value -/

/-- What a term that stores a value starts from, after its tick. Proof-only evidence. -/
public structure TermStart {width : Width} (run : Run width) (scope : Scope) (alloc after : Alloc)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (dest : Dest) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the destination may receive the value -/
  dest : DestOk run scope alloc fst ty dest
  /-- the data block holds what the term allocates -/
  fits : after.dataMax ≤ run.dataBytes

/-- A term with a type starts, after its tick, as `TermStart` says. -/
public theorem Before.start {low : Lowered} {chk : Checked} {e : Exp} {ty : Ty}
    (before : Before run low chk e st fst) (typed : chk.ty = some ty) :
    TermStart run low.scope low.before low.after st.tick { fst with cost := fst.cost + 1 } ty
      low.dest :=
  ⟨before.inv.tick,
    ((before.dest ty typed).keep (Keeps.tick (ty := none) (dest := .none)) (Alloc.Grows.refl _)).1,
    before.fits⟩

/-- Inputs describing a run sequenced after a leading `.tick 1`. This is data. -/
public structure TickStep (width : Width) where
  /-- the enclosing function run -/
  run : Run width
  /-- the lowering scope -/
  scope : Scope
  /-- the allocator state before the term -/
  alloc : Alloc
  /-- the checked type of the term -/
  ty : Option Ty
  /-- the destination of the term -/
  dest : Dest
  /-- the Flat state before the tick -/
  fst : Flat.State width.bits
  /-- the Flat state after `rest` runs -/
  fst' : Flat.State width.bits
  /-- the Core outcome -/
  out : Core.Outcome
  /-- the code after the leading `.tick 1` -/
  rest : Flat.Stmt

/-- A run that reaches a state from the state after a tick ends there from the state before it. -/
public theorem finish_after_tick {width : Width} (step : TickStep width)
    (reach : Reaches step.run.flat step.rest { step.fst with cost := step.fst.cost + 1 } step.fst')
    (finish :
      Finish step.run step.scope step.alloc step.ty step.dest
        { step.fst with cost := step.fst.cost + 1 } step.out (.normal step.fst')) :
    ∃ fuel,
      Finish step.run step.scope step.alloc step.ty step.dest step.fst step.out
        (Flat.exec step.run.flat fuel (.seq (.tick 1) step.rest) step.fst) := by
  obtain ⟨fuel, ran⟩ := (Reaches.tick (ctx := step.run.flat) step.fst 1).seq reach
  refine ⟨fuel, ?_⟩
  rw [ran]
  exact finish.restart rfl rfl

/-- A term whose code after its tick runs code that changes only temporaries, and then code that
stores its value, finishes normally with the value, as Core's term does. `store` gives the run
of the whole code after the tick, charged at most the term's word loops more than the state
`Stored` describes, and what it stores, from a destination ready for the value. -/
-- readability-allow: binders (public LowerSimValueProofs API called by LowerSimPlace)
public theorem Before.storesCharged {low : Lowered} {chk : Checked} {e : Exp}
    {fst fst₁ : Flat.State width.bits} {ty : Ty} {mid : Alloc} {rest : Flat.Stmt}
    (before : Before run low chk e st fst) (typed : chk.ty = some ty)
    (fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁)
    (grows : Alloc.Grows low.before mid ∧ Alloc.Grows mid low.after) (unit : ty = .unit → v = .unit)
    (store :
      StoreReady run low.scope mid st.tick fst₁ ty low.dest →
        ∃ fst₂ charged,
          charged ≤ low.after.work ∧
            Reaches run.flat rest { fst with cost := fst.cost + 1 }
              { fst₂ with cost := fst₂.cost + charged } ∧
            Stored (homeIn run low.scope) mid ty v fst₁ fst₂ low.dest) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst (.value v st.tick)
        (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  have start := before.start typed
  have keep := start.dest.keep (fresh.keeps (ty := none)) grows.1
  have ready : StoreReady run low.scope mid st.tick fst₁ ty low.dest :=
    ⟨(fresh.inv start.inv).realloc (start.inv.allocated.grow grows.1), keep.1,
      Nat.le_trans grows.2.size start.fits⟩
  obtain ⟨fst₂, charged, hStore⟩ := store ready
  obtain ⟨le, reach, stored⟩ := hStore
  rw [typed]
  refine
    finish_after_tick
      ⟨run, low.scope, low.before, some ty, low.dest, fst,
        { fst₂ with cost := fst₂.cost + charged }, .value v st.tick, rest⟩
      reach
      (((stored_finish ready stored unit).after
            ⟨fresh.keeps, grows.1, start.inv.allocated, fun _ _ => keep.2⟩).charge
        ?_)
  -- the word loops are paid for by the term's step
  simpa [stored.cost, fresh.cost, State.tick, Outcome.value] using
    charge_le before.inv.cost (Nat.le_trans le before.workFits)

/-- `Before.storesCharged` for code that charges nothing after the tick. -/
-- readability-allow: binders (public LowerSimValueProofs API called by LowerSimChecked, LowerSimPlace)
public theorem Before.stores {low : Lowered} {chk : Checked} {e : Exp}
    {fst fst₁ : Flat.State width.bits} {ty : Ty} {mid : Alloc} {rest : Flat.Stmt}
    (before : Before run low chk e st fst) (typed : chk.ty = some ty)
    (fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁)
    (grows : Alloc.Grows low.before mid ∧ Alloc.Grows mid low.after) (unit : ty = .unit → v = .unit)
    (store :
      StoreReady run low.scope mid st.tick fst₁ ty low.dest →
        ∃ fst₂,
          Reaches run.flat rest { fst with cost := fst.cost + 1 } fst₂ ∧
            Stored (homeIn run low.scope) mid ty v fst₁ fst₂ low.dest) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst (.value v st.tick)
        (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) :=
  before.storesCharged typed fresh grows unit fun ready =>
    let ⟨fst₂, reach, stored⟩ := store ready
    ⟨fst₂, 0, Nat.zero_le _, reach, stored⟩

/-! ## Atoms -/

/-- A value of `Unit` that a source holds is `()`. -/
public theorem SrcAt.unit {homeOf : Path → Option PathHome} {src : Src}
    (h : SrcAt homeOf fst .unit v src) : v = .unit := by
  cases src with
  | none => exact h.2
  | word _ =>
    obtain ⟨admits, -⟩ := h
    cases v <;>
      first
      | rfl
      | simp [Ty.admits] at admits
  | pair _
  | wide _ _ =>
    cases v <;>
      first
      | rfl
      | exact absurd h (by simp [SrcAt, Holds])
  | mem _ _ =>
    obtain ⟨_, enc, -⟩ := h
    cases v <;>
      first
      | rfl
      | simp [Ty.encodeIn] at enc

/-- Context for proving disjointness between an `atomSrc` source and a pair destination. This is
data. -/
private structure AtomSrcCtx (width : Width) where
  /-- the enclosing function run -/
  run : Run width
  /-- the lowered expression -/
  low : Lowered
  /-- the checked expression -/
  chk : Checked
  /-- Core state before the atom -/
  st : State
  /-- Flat state before the atom -/
  fst : Flat.State width.bits
  /-- the atom being lowered -/
  atom : Atom
  /-- allocator state after `atomSrc` -/
  mid : Alloc
  /-- code, source, and type returned by `atomSrc` -/
  res : Flat.Stmt × Src × Ty

/-- Proof obligations shared by `atomSrc_wide_apart` and `atomSrc_mem_apart`. This is proof-only
evidence. -/
private structure AtomSrcReady {width : Width} (ctx : AtomSrcCtx width) : Prop where
  /-- pre-state invariant for the atom expression -/
  before : Before ctx.run ctx.low ctx.chk (.atom ctx.atom) ctx.st ctx.fst
  /-- checked expression has a type -/
  chkTy : ∃ t, ctx.chk.ty = some t
  /-- `atomSrc` lowers cleanly to `ctx.res` -/
  srcOk : atomSrc ctx.low.scope ctx.atom ctx.low.before = .ok (ctx.res, ctx.mid)

/-- A wide source produced by `atomSrc` never has its high operand equal to a fresh pair
destination slot. -/
private theorem atomSrc_wide_apart {ctx : AtomSrcCtx width} (ready : AtomSrcReady ctx)
    {lo hi : Flat.Operand} {g : Nat} (hSrc : ctx.res.2.1 = .wide lo hi)
    (hDest : ctx.low.dest = .pair g) : hi ≠ .slot g := by
  obtain ⟨t, hChkTy⟩ := ready.chkTy
  have srcOk := ready.srcOk
  cases hAtom : ctx.atom with
  | unit =>
    rw [hAtom] at srcOk
    obtain ⟨hRes, _⟩ := M.pure_ok.1 (by simpa only [atomSrc] using srcOk)
    rw [← hRes] at hSrc
    cases hSrc
  | lit _ _ =>
    rw [hAtom] at srcOk
    simp only [atomSrc] at srcOk
    split at srcOk
    · obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
      rw [← hRes] at hSrc
      cases hSrc
      simp
    · obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
      rw [← hRes] at hSrc
      cases hSrc
  | var idx =>
    rw [hAtom] at srcOk
    simp only [atomSrc, varSrc] at srcOk
    cases hv : ctx.low.scope.vars[idx]? with
    | none => simp [hv] at srcOk
    | some var =>
      simp only [hv] at srcOk
      cases home : var.home with
      | none =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        rw [← hRes] at hSrc
        cases hSrc
      | frame _ =>
        simp only [home] at srcOk
        have hPure := valFresh_bind_ok srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 hPure
        rw [← hRes] at hSrc
        cases hSrc
      | slot n =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        rw [← hRes] at hSrc
        cases hty : var.ty <;> simp only [hty, Ty.isWide] at hSrc <;> (try cases hSrc)
        split at hSrc
        case isTrue hwide =>
          cases hSrc
          have hwideW : Ty.isWide width var.ty = true := by
            simp only [hty, Ty.isWide, ← ready.before.inv.scopeWidth]
            simpa using hwide
          have hnot :=
            (ready.before.dest t hChkTy).fresh.1 g (by simp [hDest, destSlots]) _
              (List.mem_of_getElem? (cellsOf_var (run := ctx.run) hv))
          intro heq
          cases heq
          exact hnot (by simp [varCell, home, hwideW, Cell.slots])
        · cases hSrc

/-- A memory-backed source produced by `atomSrc` uses a fresh address slot distinct from any
pre-existing pair destination slot. -/
private theorem atomSrc_mem_apart {ctx : AtomSrcCtx width} (ready : AtomSrcReady ctx)
    {slot off g : Nat} (hSrc : ctx.res.2.1 = .mem slot off) (hDest : ctx.low.dest = .pair g) :
    slot ≠ g := by
  obtain ⟨t, hChkTy⟩ := ready.chkTy
  have g_lt : g < ctx.low.before.nextSlot :=
    ((ready.before.dest t hChkTy).below g (by simp [hDest, destSlots])).1
  have srcOk := ready.srcOk
  cases hAtom : ctx.atom with
  | unit =>
    rw [hAtom] at srcOk
    obtain ⟨hRes, _⟩ := M.pure_ok.1 (by simpa only [atomSrc] using srcOk)
    rw [← hRes] at hSrc
    cases hSrc
  | lit _ _ =>
    rw [hAtom] at srcOk
    simp only [atomSrc] at srcOk
    split at srcOk <;>
      · obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        rw [← hRes] at hSrc
        cases hSrc
  | var idx =>
    rw [hAtom] at srcOk
    simp only [atomSrc, varSrc] at srcOk
    cases hv : ctx.low.scope.vars[idx]? with
    | none => simp [hv] at srcOk
    | some var =>
      simp only [hv] at srcOk
      cases home : var.home with
      | none =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        rw [← hRes] at hSrc
        cases hSrc
      | slot _ =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        rw [← hRes] at hSrc
        cases hty : var.ty with
        | scalar _ =>
          simp only [hty, Ty.isWide] at hSrc
          split at hSrc <;> cases hSrc
        | _ =>
          simp only [hty, Ty.isWide] at hSrc
          cases hSrc
      | frame _ =>
        simp only [home] at srcOk
        have hPure := valFresh_bind_ok srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 hPure
        rw [← hRes] at hSrc
        cases hSrc
        omega

/-- An atom simulates: the code that finds it, then the copy to the destination. -/
public theorem atom_sim (width : Width) (a : Atom) : ExpSim width (.atom a) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_atom] at lowered
  obtain ⟨srcRes, mid, hSrc⟩ := valBind_ok lowered
  obtain ⟨copyCode, afterCopy, hCopy⟩ := valBind_ok hSrc.2
  obtain ⟨lowCode, afterEq⟩ := M.pure_ok.1 hCopy.2
  subst afterEq
  have typedH := before.typed
  simp only [Check.typeOf] at typedH
  obtain ⟨t, typed, chkTyPure⟩ := valExBind_ok typedH
  have chkTy : some t = chk.ty := Except.ok.inj chkTyPure
  obtain rfl := atomSrc_typed before.agrees typed hSrc.1
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨val, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  obtain ⟨fst₁, found⟩ := atomSrc_found before.inv.tick hSrc.1 value
  rw [← lowCode]
  refine
    before.storesCharged chkTy.symm found.fresh
      ⟨valGrows_atomSrc hSrc.1,
        grows_copy low.scope.width srcRes.2.2 srcRes.2.1 low.dest _ _ _ hCopy.1⟩
      (fun unit => by
        have hUnit := found.holds
        rw [unit] at hUnit
        exact hUnit.unit)
      fun ready => ?_
  have copyOk : copy width srcRes.2.2 srcRes.2.1 low.dest mid = .ok (copyCode, low.after) := by
    rw [← before.inv.scopeWidth]
    exact hCopy.1
  let srcReady : AtomSrcReady ⟨run, low, chk, st, fst, a, mid, srcRes⟩ :=
    ⟨before, ⟨_, chkTy.symm⟩, hSrc.1⟩
  have pairApart :
    (∀ lo hi g, srcRes.2.1 = .wide lo hi → low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ slot off g, srcRes.2.1 = .mem slot off → low.dest = .pair g → slot ≠ g) :=
    ⟨fun _ _ _ hs hd => atomSrc_wide_apart srcReady hs hd, fun _ _ _ hs hd =>
      atomSrc_mem_apart srcReady hs hd⟩
  obtain ⟨fst₂, charged, cOut⟩ :=
    copy_stored_out
      ⟨run.flat, homeIn run low.scope, mid, low.after, srcRes.2.2, val, srcRes.2.1, low.dest,
        copyCode, fst₁⟩
      (found.copyReady ready pairApart) copyOk
  have hWork := cOut.workLe
  dsimp only at hWork
  have hG := (valGrows_atomSrc hSrc.1).work
  exact ⟨fst₂, charged, by omega, found.reach.seq cOut.reach, cOut.stored⟩

/-- Every scalar is below `2 ^ 64` on a 64-bit target. -/
public theorem Scalar.size_le_64 (bits : width.bits = 64) (s : Scalar) : s.size width ≤ 2 ^ 64 := by
  cases s <;> simp [Scalar.size, bits]

/-- A binary operation on numbers of its type gives a scalar of its result type. -/
private theorem BinOp.apply_fits {op : Core.BinOp} {ty : Scalar} {x y : Nat}
    (h : op.apply width ty x y = some v) (hx : x < ty.size width) (hy : y < ty.size width) :
    v = .scalar (binResult op ty) (valNumber v) ∧ valNumber v < (binResult op ty).size width := by
  obtain ⟨k, pow⟩ : ∃ k, ty.size width = 2 ^ k := by
    cases ty <;>
      first
      | exact ⟨64, rfl⟩
      | exact ⟨8, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨width.bits, rfl⟩
      | exact ⟨32, rfl⟩
  have pos : 0 < ty.size width := by omega
  by_cases signed : (ty.signed && op.isSigned) = true
  · simp only [Core.BinOp.apply, signed, ↓reduceIte] at h
    have hSigned : ty.signed = true := by
      simp only [Bool.and_eq_true] at signed
      exact signed.1
    rcases Scalar.signed_cases hSigned with rfl | rfl <;> cases op <;>
      simp only [Core.BinOp.applySigned, Scalar.result] at h <;>
      (try split at h) <;>
      (try simp only [reduceCtorEq] at h) <;>
      (try obtain rfl := Option.some.inj h) <;>
      simp only [binResult, valNumber, true_and, Scalar.ofInt, Scalar.size] <;>
      first
      | omega
      | (split <;> simp)
  rw [Core.BinOp.apply_of_nat (by simpa using signed)] at h
  cases op <;> simp only [Core.BinOp.applyNat, Scalar.result] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;>
    (try obtain rfl := Option.some.inj h) <;>
    simp only [binResult, valNumber, true_and]
  all_goals
    first
    | (split <;> simp [Scalar.size])
    | ( simp only [Bool.and_eq_true, decide_eq_true_eq] at *
        first
        | omega
        | exact ‹_ ∧ _›.2)
    | exact Nat.mod_lt _ pos
    | ( rw [pow] at hx hy ⊢
        first
        | exact Nat.and_lt_two_pow _ hy
        | exact Nat.or_lt_two_pow hx hy
        | exact Nat.xor_lt_two_pow hx hy)
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
    | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
    | exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx hy)

/-- A cell that holds a scalar holds a number below its type's size. -/
private theorem Holds.scalar_lt {homeOf : Path → Option PathHome} {cell : Cell} {n : Nat}
    (h : Holds width homeOf fst cell (.scalar s n)) : n < s.size width := by
  rcases cell with ⟨cty, cplace, _⟩
  cases cplace with
  | none => simp [Holds] at h
  | pair
    _ =>
    cases cty <;> simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    revert h
    simp only [and_imp]
    intro hTy _ _ hLt _ _
    rw [← hTy]
    exact hLt
  | slot
    _ =>
    cases cty <;>
      simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, reduceCtorEq,
        false_and] at h
    rw [← h.1.1]
    exact h.1.2
  | mem _ =>
    obtain ⟨_, enc, -⟩ := h
    cases cty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at enc
    split at enc <;> cases enc
    next hMatch =>
      rw [← hMatch.1]
      exact hMatch.2

/-- A cell of a scalar type that holds a scalar holds one of its type. -/
private theorem Holds.scalar_ty {homeOf : Path → Option PathHome} {cell : Cell} {s s' : Scalar}
    {n : Nat} (h : Holds width homeOf fst cell (.scalar s' n)) (ty : cell.ty = .scalar s) :
    s' = s := by
  rcases cell with ⟨cty, cp, _⟩
  dsimp only at ty
  subst ty
  cases cp with
  | none => cases h.1
  | pair _ =>
    simp only [Holds] at h
    exact h.1.symm
  | slot _ =>
    simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    first
    | exact h.1.1
    | exact h.1.1.symm
  | mem _ =>
    obtain ⟨_, enc, -⟩ := h
    simp only [Ty.encodeIn, Ty.encode] at enc
    split at enc <;> cases enc
    first
    | exact ‹s' = s ∧ _›.1
    | exact ‹s = s' ∧ _›.1.symm

/-- An atom the checker gives a scalar type has a scalar of that type as its value. -/
-- readability-allow: binders (public LowerSimValueProofs API called by LowerCtAtoms, LowerCtExpr)
public theorem Inv.atom_scalar (inv : Inv run scope alloc st fst) {ctx : Check.Ctx}
    (agrees : Agrees scope ctx) {s s' : Scalar} {n : Nat}
    (typed : Check.atomTy ctx a = .ok (.scalar s))
    (value : a.eval width st.cells = some (.scalar s' n)) : s' = s := by
  cases a with
  | unit => simp [Atom.eval] at value
  | lit =>
    simp only [Check.atomTy, Atom.eval] at typed value
    split at typed <;> (try cases typed)
    split at value <;> (try cases value)
    rfl
  | var idx =>
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    simp only [Atom.eval] at value
    cases hc : ctx.vars[idx]? <;> cases hv : scope.vars[idx]? <;>
      simp only [hc, hv, List.getElem?_map, Option.map_some, Option.map_none, reduceCtorEq,
        Option.some.injEq, Except.ok.injEq] at typed same
    refine (inv.cells.2 idx _ _ (cellsOf_var hv) value).scalar_ty ?_
    unfold varCell
    split <;> (try split) <;> (try split) <;> simp [← same, typed]

/-- An atom whose value is a scalar has a number below its type's size. -/
public theorem Inv.atom_lt (inv : Inv run scope alloc st fst) {n : Nat}
    (value : a.eval width st.cells = some (.scalar s n)) : n < s.size width := by
  cases a with
  | unit => simp [Atom.eval] at value
  | lit =>
    simp only [Atom.eval] at value
    split at value <;> cases value
    exact ‹_›
  | var idx =>
    simp only [Atom.eval] at value
    have lt := (List.getElem?_eq_some_iff.1 value).1
    rw [inv.cells.1] at lt
    exact (inv.cells.2 idx _ _ (List.getElem?_eq_getElem lt) value).scalar_lt

/-- A word-slot source produced by `atomSrc` lies below the allocator's `nextSlot`. -/
private theorem atomSrc_word_slot_below {alloc mid : Alloc} (inv : Inv run scope alloc st fst)
    {res : Flat.Stmt × Src × Ty} {k : Nat} (srcOk : atomSrc scope a alloc = .ok (res, mid))
    (hSrc : res.2.1 = .word (.slot k)) : k < mid.nextSlot := by
  cases a with
  | unit =>
    obtain ⟨hRes, _⟩ := M.pure_ok.1 (by simpa only [atomSrc] using srcOk)
    rw [← hRes] at hSrc
    cases hSrc
  | lit =>
    simp only [atomSrc] at srcOk
    split at srcOk <;>
      · obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        rw [← hRes] at hSrc
        cases hSrc
  | var idx =>
    cases hv : scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at srcOk
    | some var =>
      have cell := List.mem_of_getElem? (cellsOf_var (run := run) hv)
      simp only [atomSrc, varSrc, hv] at srcOk
      cases home : var.home with
      | none =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        rw [← hRes] at hSrc
        cases hSrc
      | frame _ =>
        simp only [home] at srcOk
        have hPure := valFresh_bind_ok srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 hPure
        rw [← hRes] at hSrc
        cases hSrc
      | slot m =>
        simp only [home] at srcOk
        obtain ⟨hRes, hMid⟩ := M.pure_ok.1 srcOk
        subst hMid
        rw [← hRes] at hSrc
        have hnotWide : ¬Ty.isWide scope.width var.ty = true := by
          intro hw
          cases hty : var.ty <;> simp [hty] at hw <;> simp [hty, hw] at hSrc <;> cases hSrc
        have hk : k = m := by
          cases hty : var.ty <;> simp only [hty] at hSrc <;>
            (try (
                  simp [Ty.isWide] at hSrc
                  exact hSrc.symm)) <;>
            (try cases hSrc) <;>
            try exact hSrc.symm
          have hnw := hnotWide
          rw [hty] at hnw
          simp [hnw] at hSrc
          exact hSrc.symm
        have hnw' : Ty.isWide width var.ty = false := by
          rw [← inv.scopeWidth]
          exact Bool.eq_false_iff.mpr hnotWide
        have hMem : k ∈ (cellsOf run scope).flatMap Cell.slots := by
          refine List.mem_flatMap.2 ⟨varCell width run.dataAddr var, cell, ?_⟩
          rw [hk]
          cases hty : var.ty <;> (try rw [hty] at hnw') <;>
            simp [varCell, home, hty, hnw', Cell.slots]
        exact (inv.allocated.slots k hMem).1

/-- The slot `atomOperand` gives an atom was allocated before the lowering after it. -/
public theorem atomOperand_below {alloc after : Alloc} (inv : Inv run scope alloc st fst)
    {code : Flat.Stmt} {k : Nat}
    (lowered : atomOperand scope a alloc = .ok ((code, .slot k), after)) : k < after.nextSlot := by
  simp only [atomOperand] at lowered
  obtain ⟨srcRes, mid, hSrc⟩ := valBind_ok lowered
  have rest := hSrc.2
  cases hKind : srcRes.2.1 with
  | word op =>
    rw [hKind] at rest
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 rest
    subst hAfter
    have hOp : op = .slot k := congrArg Prod.snd hPair
    subst hOp
    exact atomSrc_word_slot_below inv hSrc.1 hKind
  | mem slot off =>
    rw [hKind] at rest
    have hAfterFresh := valFresh_bind_ok rest
    obtain ⟨copyCode, afterCopy, hCopy⟩ := valBind_ok hAfterFresh
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hCopy.2
    subst hAfter
    have hSlot : mid.nextSlot = k := Flat.Operand.slot.inj (congrArg Prod.snd hPair)
    have hGrows :=
      (grows_copy scope.width srcRes.2.2 (.mem slot off) (.slot mid.nextSlot) _ _ _ hCopy.1).slots
    simp only at hGrows
    omega
  | _ =>
    rw [hKind] at rest
    simp at rest

/-- Inputs for executing `binCode` on two already-evaluated operands. This is data. -/
private structure BinCodeInput (width : Width) where
  /-- the Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- the starting Flat state -/
  st : Flat.State width.bits
  /-- the Core binary operator -/
  op : Core.BinOp
  /-- the operand scalar type -/
  ty : Scalar
  /-- the left operand's natural value -/
  x : Nat
  /-- the right operand's natural value -/
  y : Nat
  /-- the destination slot -/
  slot : Nat
  /-- the left Flat operand -/
  lhs : Flat.Operand
  /-- the right Flat operand -/
  rhs : Flat.Operand
  /-- the Core result value -/
  res : Val

/-- Proof obligations for `binCode_reaches`. This is proof-only evidence. -/
private structure BinCodeReady {width : Width} (inp : BinCodeInput width) : Prop where
  /-- the scalar fits in one machine word -/
  small : inp.ty.bytes width ≤ width.bytes
  /-- the left operand holds `inp.x`'s word -/
  lhsWord : inp.lhs.eval inp.st.frame = BitVec.ofNat width.bits (inp.ty.word width inp.x)
  /-- the right operand holds `inp.y`'s word -/
  rhsWord : inp.rhs.eval inp.st.frame = BitVec.ofNat width.bits (inp.ty.word width inp.y)
  /-- `inp.x` fits in `inp.ty` -/
  xLt : inp.x < inp.ty.size width
  /-- `inp.y` fits in `inp.ty` -/
  yLt : inp.y < inp.ty.size width
  /-- Core's binary operator yields `inp.res` -/
  applied : inp.op.apply width inp.ty inp.x inp.y = some inp.res

/-- The code of a binary operation on the operands' words puts the Core result's word in its
slot. -/
private theorem binCode_reaches (inp : BinCodeInput width) (ready : BinCodeReady inp) :
    Reaches inp.ctx (binCode width inp.op inp.ty inp.slot inp.lhs inp.rhs) inp.st
      { inp.st with
        frame :=
          inp.st.frame.set inp.slot
            (BitVec.ofNat width.bits
              ((binResult inp.op inp.ty).word width (valNumber inp.res))) } := by
  have hExec := exec_binCode inp.ctx 0 inp.op inp.ty inp.slot inp.lhs inp.rhs inp.st
  rw [ready.lhsWord, ready.rhsWord,
    binWord_correct inp.op inp.ty inp.x inp.y inp.res ready.small ready.xLt ready.yLt
      ready.applied] at hExec
  exact ⟨3, hExec⟩

/-! ## Binary operations -/

/-- An atom with a scalar number has that scalar as its value. -/
public theorem Atom.evalScalar_eval {cells : List Val} {x : Nat}
    (h : a.evalScalar width cells s = some x) : a.eval width cells = some (.scalar s x) := by
  unfold Atom.evalScalar at h
  cases hev : a.eval width cells <;> simp only [hev, reduceCtorEq] at h
  next v =>
    cases v <;> simp only [reduceCtorEq] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next eq => rw [eq, h]

/-- Unpacked scalar numbers from matching two `Atom.evalScalar` calls. This is proof-only
evidence. -/
public structure EvalScalarBoth {α : Type} (width : Width) (cells : List Val) (s : Scalar)
    (l r : Atom) (f : Nat → Nat → Option α) (out : α) (x y : Nat) : Prop where
  /-- left atom evaluates to `x` -/
  lhs : l.evalScalar width cells s = some x
  /-- right atom evaluates to `y` -/
  rhs : r.evalScalar width cells s = some y
  /-- combining `x` and `y` yields `out` -/
  applied : f x y = some out

/-- Two atoms that both have scalar numbers give those numbers to what is computed from them. -/
public theorem evalScalar_both {α : Type} {cells : List Val} {l r : Atom} {f : Nat → Nat → Option α}
    {out : α}
    (h :
      (match l.evalScalar width cells s, r.evalScalar width cells s with
        | some x, some y => f x y
        | _, _ => none) =
        some out) :
    ∃ x y, EvalScalarBoth width cells s l r f out x y := by
  split at h <;>
    first
    | exact ⟨_, _, ‹_›, ‹_›, h⟩
    | cases h

/-- The operands of an operation hold the words of their numbers after their code. Proof-only
evidence. -/
public structure Operands {width : Width} (alloc : Alloc) (fst fst' : Flat.State width.bits)
    (a b : Flat.Operand) (s : Scalar) (x y : Nat) : Prop where
  /-- the code changes only temporaries -/
  fresh : OnlyFresh alloc fst fst'
  /-- the first operand holds the first number's word -/
  first : a.eval fst'.frame = BitVec.ofNat width.bits (s.word width x)
  /-- the second operand holds the second number's word -/
  second : b.eval fst'.frame = BitVec.ofNat width.bits (s.word width y)

/-- Execution outcome of evaluating two scalar atom operands sequentially. This is proof-only
evidence. -/
public structure OperandsReached {width : Width} (run : Run width) (alloc : Alloc)
    (c₁ c₂ : Flat.Stmt) (a b : Flat.Operand) (s : Scalar) (x y : Nat)
    (fst fst' : Flat.State width.bits) : Prop where
  /-- any continuation after `fst'` sequences cleanly after `c₁` and `c₂` -/
  seqCont :
    ∀ rest fst'',
      Reaches run.flat rest fst' fst'' → Reaches run.flat (.seq c₁ (.seq c₂ rest)) fst fst''
  /-- the two operand statements reach `fst'` -/
  reach : Reaches run.flat (.seq c₁ c₂) fst fst'
  /-- both operands hold their scalar words and only temporaries changed -/
  operands : Operands alloc fst fst' a b s x y

/-- The code of two scalar operands runs one after the other, and both keep their words. -/
-- readability-allow: binders (public LowerSimValueProofs API called by LowerSimChecked)
public theorem operands_reach {alloc m₁ m₂ : Alloc} (inv : Inv run scope alloc st fst)
    {lhs rhs : Atom} {c₁ c₂ : Flat.Stmt} {a b : Flat.Operand} {x y : Nat}
    (h₁ : atomOperand scope lhs alloc = .ok ((c₁, a), m₁))
    (h₂ : atomOperand scope rhs m₁ = .ok ((c₂, b), m₂))
    (vx : lhs.evalScalar width st.cells s = some x)
    (vy : rhs.evalScalar width st.cells s = some y) :
    ∃ fst', OperandsReached run alloc c₁ c₂ a b s x y fst fst' := by
  have g₁ := valGrows_atomOperand h₁
  obtain ⟨fst₁, w₁⟩ :=
    atomOperand_word_out (req := ⟨run, scope, alloc, m₁, st, fst, lhs, s, x⟩) inv h₁
      (Atom.evalScalar_eval vx)
  obtain ⟨fst₂, w₂⟩ :=
    atomOperand_word_out (req := ⟨run, scope, m₁, m₂, st, fst₁, rhs, s, y⟩)
      ((w₁.fresh.inv inv).realloc (inv.allocated.grow g₁)) h₂ (Atom.evalScalar_eval vy)
  refine
    ⟨fst₂, fun _ _ r => Reaches.seq w₁.reach (Reaches.seq w₂.reach r),
      Reaches.seq w₁.reach w₂.reach, w₁.fresh.trans (w₂.fresh.mono g₁.slots), ?_, w₂.word⟩
  cases a with
  | imm _ => exact w₁.word
  | slot k =>
    have aw := w₁.word
    simp only [Flat.Operand.eval] at aw ⊢
    rw [w₂.fresh.slots k (atomOperand_below inv h₁), aw]

/-- Named bundle for `toDestWide_stored`'s builder postcondition. This is proof-only evidence. -/
private structure WideOpStep (ctx : Flat.Ctx 32) (a₀ a₁ : Alloc) (mc : Flat.Stmt) (rlo rhi n : Nat)
    (fst₁ fst' : Flat.State 32) (charged : Nat) : Prop where
  /-- slot allocation grows monotonically -/
  slotsLe : a₀.nextSlot ≤ a₁.nextSlot
  /-- work budget accounts for the charged work -/
  workLe : a₀.work + charged ≤ a₁.work
  /-- the builder code reaches `fst'` with `charged` extra cost -/
  reach : Reaches ctx mc fst₁ { fst' with cost := fst'.cost + charged }
  /-- pre-existing slots other than `rlo` and `rhi` are unchanged -/
  slots : ∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst₁.frame.slots k
  /-- data address is unchanged -/
  dataAddr : fst'.frame.dataAddr = fst₁.frame.dataAddr
  /-- memory is unchanged -/
  mem : fst'.mem = fst₁.mem
  /-- world is unchanged -/
  world : fst'.world = fst₁.world
  /-- base cost is unchanged -/
  cost : fst'.cost = fst₁.cost
  /-- low result slot holds `n % 2 ^ 32` -/
  lo : fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32)
  /-- high result slot holds `n / 2 ^ 32` -/
  hi : fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)

/-- Checked type of a binary operation matches `binResult op ty`. -/
private theorem bin_sim_chkTy {low : Lowered} {chk : Checked} {op : Core.BinOp} {ty : Scalar}
    {lhs rhs : Atom} (before : Before run low chk (.bin op ty lhs rhs) st fst) :
    chk.ty = some (.scalar (binResult op ty)) := by
  have hTyped := before.typed
  simp only [Check.typeOf] at hTyped
  obtain ⟨_, _, hAfterLhs⟩ := valExBind_ok hTyped
  obtain ⟨_, _, hAfterRhs⟩ := valExBind_ok hAfterLhs
  obtain ⟨t, typed, eqPure⟩ := valExBind_ok hAfterRhs
  have eq : some t = chk.ty := Except.ok.inj eqPure
  cases op <;> simp only [Check.binTy] at typed <;> (try split at typed) <;>
    simp only [Except.ok.injEq, reduceCtorEq] at typed <;>
    cases typed <;>
    simp only [binResult, eq]

/-- Shared unpacked data for simulating a binary operation. This is data. -/
private structure BinStart (width : Width) where
  /-- the enclosing function run -/
  run : Run width
  /-- the lowered expression -/
  low : Lowered
  /-- the checked expression -/
  chk : Checked
  /-- the Core binary operator -/
  op : Core.BinOp
  /-- the operand scalar type -/
  ty : Scalar
  /-- the left operand atom -/
  lhs : Atom
  /-- the right operand atom -/
  rhs : Atom
  /-- the Core state before the operation -/
  st : State
  /-- the Flat state before the operation -/
  fst : Flat.State width.bits
  /-- the left scalar value -/
  x : Nat
  /-- the right scalar value -/
  y : Nat
  /-- the Core result value -/
  val : Val

/-- Shared unpacked proof obligations for simulating a binary operation. This is proof-only
evidence. -/
private structure BinStartOk {width : Width} (b : BinStart width) : Prop where
  /-- pre-state invariant for the binary operation -/
  before : Before b.run b.low b.chk (.bin b.op b.ty b.lhs b.rhs) b.st b.fst
  /-- checked type equals `binResult b.op b.ty` -/
  chkTy : b.chk.ty = some (.scalar (binResult b.op b.ty))
  /-- left atom evaluates to `b.x` -/
  hx : b.lhs.evalScalar width b.st.cells b.ty = some b.x
  /-- right atom evaluates to `b.y` -/
  hy : b.rhs.evalScalar width b.st.cells b.ty = some b.y
  /-- Core binary operator produces `b.val` -/
  applied : b.op.apply width b.ty b.x b.y = some b.val
  /-- `b.x` fits in `b.ty` -/
  ltx : b.x < b.ty.size width
  /-- `b.y` fits in `b.ty` -/
  lty : b.y < b.ty.size width
  /-- `b.val` is a scalar of `binResult b.op b.ty` -/
  vEq : b.val = .scalar (binResult b.op b.ty) (valNumber b.val)
  /-- `valNumber b.val` fits in `binResult b.op b.ty` -/
  vLt : valNumber b.val < (binResult b.op b.ty).size width

/-- Two already-evaluated 64-bit operands on a 32-bit target. This is data. -/
private structure WideBinOps where
  /-- code for the left wide operand -/
  c1 : Flat.Stmt
  /-- low 32-bit operand of the left value -/
  alo : Flat.Operand
  /-- high 32-bit operand of the left value -/
  ahi : Flat.Operand
  /-- allocator state after lowering the left operand -/
  m1 : Alloc
  /-- code for the right wide operand -/
  c2 : Flat.Stmt
  /-- low 32-bit operand of the right value -/
  blo : Flat.Operand
  /-- high 32-bit operand of the right value -/
  bhi : Flat.Operand
  /-- allocator state after lowering both operands -/
  m2 : Alloc
  /-- Flat state after evaluating both operands -/
  fst₂ : Flat.State 32

/-- Proof obligations for two evaluated 64-bit operands on a 32-bit target. This is proof-only
evidence. -/
private structure WideBinOpsOk (b : BinStart .w32) (ops : WideBinOps) : Prop where
  /-- allocator grows across the first operand -/
  g1 : Alloc.Grows b.low.before ops.m1
  /-- allocator grows across the second operand -/
  g2 : Alloc.Grows ops.m1 ops.m2
  /-- both operand statements reach `ops.fst₂` -/
  reach :
    ∀ rest fst',
      Reaches b.run.flat rest ops.fst₂ fst' →
        Reaches b.run.flat (.seq ops.c1 (.seq ops.c2 rest)) { b.fst with cost := b.fst.cost + 1 }
          fst'
  /-- the two operand statements alone reach `ops.fst₂` -/
  reachPair : Reaches b.run.flat (.seq ops.c1 ops.c2) { b.fst with cost := b.fst.cost + 1 } ops.fst₂
  /-- only temporaries above `b.low.before` changed -/
  fresh : OnlyFresh b.low.before { b.fst with cost := b.fst.cost + 1 } ops.fst₂
  /-- left low operand slots lie below `ops.m2.nextSlot` -/
  aloB : ∀ m ∈ operandSlots ops.alo, m < ops.m2.nextSlot
  /-- left high operand slots lie below `ops.m2.nextSlot` -/
  ahiB : ∀ m ∈ operandSlots ops.ahi, m < ops.m2.nextSlot
  /-- right low operand slots lie below `ops.m2.nextSlot` -/
  bloB : ∀ m ∈ operandSlots ops.blo, m < ops.m2.nextSlot
  /-- right high operand slots lie below `ops.m2.nextSlot` -/
  bhiB : ∀ m ∈ operandSlots ops.bhi, m < ops.m2.nextSlot
  /-- left low operand holds `b.x % 2 ^ 32` -/
  halo : ops.alo.eval ops.fst₂.frame = BitVec.ofNat 32 (b.x % 2 ^ 32)
  /-- left high operand holds `b.x / 2 ^ 32` -/
  hahi : ops.ahi.eval ops.fst₂.frame = BitVec.ofNat 32 (b.x / 2 ^ 32)
  /-- right low operand holds `b.y % 2 ^ 32` -/
  hblo : ops.blo.eval ops.fst₂.frame = BitVec.ofNat 32 (b.y % 2 ^ 32)
  /-- right high operand holds `b.y / 2 ^ 32` -/
  hbhi : ops.bhi.eval ops.fst₂.frame = BitVec.ofNat 32 (b.y / 2 ^ 32)
  /-- `b.x < 2 ^ 64` -/
  lx64 : b.x < 2 ^ 64
  /-- `b.y < 2 ^ 64` -/
  ly64 : b.y < 2 ^ 64
  /-- operand scalar type is 64-bit -/
  ty64 : b.ty = .u64 ∨ b.ty = .i64

/-- Raw lowering results of the two 64-bit operands before execution. This is data. -/
private structure WideBinRaw where
  /-- left operand code and pair -/
  res1 : Flat.Stmt × Flat.Operand × Flat.Operand
  /-- allocator state after lowering the left operand -/
  m1 : Alloc
  /-- right operand code and pair -/
  res2 : Flat.Stmt × Flat.Operand × Flat.Operand
  /-- allocator state after lowering the right operand -/
  m2 : Alloc

/-- Evaluating two 64-bit operands sequentially produces a `WideBinOpsOk` bundle. -/
private theorem eval_wide_bin_ops {b : BinStart .w32} {raw : WideBinRaw} (ok : BinStartOk b)
    (hty64 : b.ty = .u64 ∨ b.ty = .i64)
    (h1 : atomWide b.low.scope b.lhs b.low.before = .ok (raw.res1, raw.m1))
    (h2 : atomWide b.low.scope b.rhs raw.m1 = .ok (raw.res2, raw.m2)) :
    ∃ fst₂,
      WideBinOpsOk b
        ⟨raw.res1.1, raw.res1.2.1, raw.res1.2.2, raw.m1, raw.res2.1, raw.res2.2.1, raw.res2.2.2,
          raw.m2, fst₂⟩ := by
  have hwide : Width.w32.bytes < b.ty.bytes .w32 := by
    rcases hty64 with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have inv := ok.before.inv.tick
  have g1 := valGrows_atomWide h1
  have g2 := valGrows_atomWide h2
  obtain ⟨fst₁, w₁⟩ :=
    atomWide_word_out (req :=
      ⟨b.run, b.low.scope, b.low.before, raw.m1, b.st.tick, { b.fst with cost := b.fst.cost + 1 },
        b.lhs, b.ty, b.x⟩)
      inv h1 (Atom.evalScalar_eval ok.hx) hwide
  have inv₁ := (w₁.fresh.inv inv).realloc (inv.allocated.grow g1)
  obtain ⟨fst₂, w₂⟩ :=
    atomWide_word_out (req :=
      ⟨b.run, b.low.scope, raw.m1, raw.m2, b.st.tick, fst₁, b.rhs, b.ty, b.y⟩) inv₁ h2
      (Atom.evalScalar_eval ok.hy) hwide
  have aloB₁ := atomWide_below inv (Atom.evalScalar_eval ok.hx) h1
  have halo₂ : raw.res1.2.1.eval fst₂.frame = BitVec.ofNat 32 (b.x % 2 ^ 32) := by
    cases hAlo : raw.res1.2.1 with
    | imm _ => simpa [hAlo, Width.w32] using w₁.lo
    | slot k =>
      have hLo := w₁.lo
      simp only [hAlo, Flat.Operand.eval] at hLo ⊢
      rw [w₂.fresh.slots k (aloB₁ k (by simp [hAlo, operandSlots]))]
      simpa [Width.w32] using hLo
  have hahi₂ : raw.res1.2.2.eval fst₂.frame = BitVec.ofNat 32 (b.x / 2 ^ 32) := by
    cases hAhi : raw.res1.2.2 with
    | imm _ => simpa [hAhi, Width.w32] using w₁.hi
    | slot k =>
      have hHi := w₁.hi
      simp only [hAhi, Flat.Operand.eval] at hHi ⊢
      rw [w₂.fresh.slots k (aloB₁ k (by simp [hAhi, operandSlots]))]
      simpa [Width.w32] using hHi
  exact
    ⟨fst₂,
      { g1, g2
        reach := fun _ _ r => w₁.reach.seq (w₂.reach.seq r)
        reachPair := w₁.reach.seq w₂.reach
        fresh := w₁.fresh.trans (w₂.fresh.mono g1.slots)
        aloB := fun m hm => Nat.lt_of_lt_of_le (aloB₁ m (by simp [hm])) g2.slots
        ahiB := fun m hm => Nat.lt_of_lt_of_le (aloB₁ m (by simp [hm])) g2.slots
        bloB := fun m hm => atomWide_below inv₁ (Atom.evalScalar_eval ok.hy) h2 m (by simp [hm])
        bhiB := fun m hm => atomWide_below inv₁ (Atom.evalScalar_eval ok.hy) h2 m (by simp [hm])
        halo := halo₂, hahi := hahi₂
        hblo := by simpa [Width.w32] using w₂.lo
        hbhi := by simpa [Width.w32] using w₂.hi
        lx64 := by
          have ltx := ok.ltx
          rcases hty64 with h | h <;> simpa [h, Scalar.size] using ltx
        ly64 := by
          have lty := ok.lty
          rcases hty64 with h | h <;> simpa [h, Scalar.size] using lty
        ty64 := hty64 }⟩

/-- Named bundle for `binWideCmpCode_reaches`. This is proof-only evidence. -/
private structure WideCmpOut (ctx : Flat.Ctx 32) (m₀ m₁ : Alloc) (t : Nat) (cmp : Flat.Stmt)
    (fst₂ st' : Flat.State 32) (v : Val) : Prop where
  /-- slot allocation grows monotonically -/
  slotsLe : m₀.nextSlot ≤ m₁.nextSlot
  /-- work budget is unchanged -/
  workEq : m₁.work = m₀.work
  /-- the comparison code reaches `st'` -/
  reach : Reaches ctx cmp fst₂ st'
  /-- slots below `m₀.nextSlot` other than `t` are unchanged -/
  slots : ∀ k < m₀.nextSlot, k ≠ t → st'.frame.slots k = fst₂.frame.slots k
  /-- data address is unchanged -/
  dataAddr : st'.frame.dataAddr = fst₂.frame.dataAddr
  /-- memory is unchanged -/
  mem : st'.mem = fst₂.mem
  /-- world is unchanged -/
  world : st'.world = fst₂.world
  /-- cost is unchanged -/
  cost : st'.cost = fst₂.cost
  /-- Core result is a boolean scalar -/
  valEq : v = .scalar .bool (valNumber v)
  /-- boolean result fits in `< 2` -/
  valLt : valNumber v < 2
  /-- destination slot `t` holds the boolean result -/
  slotEq : st'.frame.slots t = BitVec.ofNat 32 (valNumber v)

/-- Target slot and allocator states for `wideCmp_out`. This is data. -/
private structure WideCmpReq where
  /-- allocator state before `binWideCmpCode` -/
  m₀ : Alloc
  /-- allocator state after `binWideCmpCode` -/
  m₁ : Alloc
  /-- destination slot for the boolean result -/
  slot : Nat
  /-- lowered comparison statement -/
  cmp : Flat.Stmt

/-- Proof obligations for `wideCmp_out`. This is proof-only evidence. -/
private structure WideCmpReqOk (b : BinStart .w32) (ops : WideBinOps) (req : WideCmpReq) :
    Prop where
  /-- starting allocator is at or above `ops.m2` -/
  ext : ops.m2.nextSlot ≤ req.m₀.nextSlot
  /-- `binWideCmpCode` succeeds into `req.slot` -/
  cmpOk :
    binWideCmpCode b.op b.ty req.slot ops.alo ops.ahi ops.blo ops.bhi req.m₀ = .ok (req.cmp, req.m₁)

/-- `binWideCmpCode_reaches` produces a named `WideCmpOut` bundle. -/
private theorem wideCmp_out {b : BinStart .w32} {ops : WideBinOps} {req : WideCmpReq}
    (ok : BinStartOk b) (opsOk : WideBinOpsOk b ops) (reqOk : WideCmpReqOk b ops req) :
    ∃ st', WideCmpOut b.run.flat req.m₀ req.m₁ req.slot req.cmp ops.fst₂ st' b.val := by
  obtain ⟨st', hCmp⟩ :=
    binWideCmpCode_reaches (ctx := b.run.flat) reqOk.cmpOk
      (fun m hm => Nat.lt_of_lt_of_le (opsOk.aloB m hm) reqOk.ext)
      (fun m hm => Nat.lt_of_lt_of_le (opsOk.ahiB m hm) reqOk.ext)
      (fun m hm => Nat.lt_of_lt_of_le (opsOk.bloB m hm) reqOk.ext)
      (fun m hm => Nat.lt_of_lt_of_le (opsOk.bhiB m hm) reqOk.ext) opsOk.halo opsOk.hahi opsOk.hblo
      opsOk.hbhi opsOk.lx64 opsOk.ly64 ok.applied opsOk.ty64
  revert hCmp
  simp only [and_imp]
  intro sLe wEq rCmp hSlots hDa hMem hW hC hVEq hVLt hT
  exact ⟨st', sLe, wEq, rCmp, hSlots, hDa, hMem, hW, hC, hVEq, hVLt, hT⟩

/-- Proof obligations for a wide comparison targeting `.slot t`. This is proof-only evidence. -/
private structure WideCmpSlotReq (b : BinStart .w32) (ops : WideBinOps) (t : Nat) : Prop where
  /-- the result type is boolean -/
  resBool : binResult b.op b.ty = .bool
  /-- the destination is `.slot t` -/
  destSlot : b.low.dest = .slot t
  /-- the lowered continuation emits `binWideCmpCode` into `t` -/
  rest :
    (do
          let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
          pure (seqs [.tick 1, ops.c1, ops.c2, cmp]))
        ops.m2 =
      .ok (b.low.code, b.low.after)

/-- Wide comparison targeting `.slot t` directly computes the boolean result into `t`. -/
private theorem bin_wide_cmp_slot {b : BinStart .w32} {ops : WideBinOps} {t : Nat}
    (ok : BinStartOk b) (opsOk : WideBinOpsOk b ops) (req : WideCmpSlotReq b ops t) :
    ∃ fuel,
      Finish b.run b.low.scope b.low.before b.chk.ty b.low.dest b.fst (.value b.val b.st.tick)
        (Flat.exec b.run.flat fuel b.low.code b.fst) := by
  obtain ⟨cmp, a', hCmpStep⟩ := valBind_ok req.rest
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 hCmpStep.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨st', cOut⟩ :=
    wideCmp_out (req := ⟨ops.m2, b.low.after, t, cmp⟩) ok opsOk ⟨Nat.le_refl _, hCmpStep.1⟩
  have chkTy : b.chk.ty = some (.scalar .bool) := by
    rw [← req.resBool]
    exact ok.chkTy
  rw [← lowCode]
  refine
    ok.before.stores chkTy opsOk.fresh
      ⟨opsOk.g1.trans opsOk.g2,
        grows_binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi _ _ _ hCmpStep.1⟩
      (by simp) fun ready => ?_
  rw [cOut.valEq, req.destSlot]
  refine ⟨st', opsOk.reach cmp st' cOut.reach, st'.frame.slots t, ?_, ?_⟩
  · refine ⟨fun k hk => ?_, cOut.dataAddr, cOut.mem, cOut.world, cOut.cost⟩
    by_cases hkt : k = t
    · rw [hkt]
      simp only [Flat.Frame.set, ↓reduceIte]
    · simp only [Flat.Frame.set, hkt, ↓reduceIte, cOut.slots k hk hkt]
      rfl
  · simp [Holds, Ty.admits, wordOf, Scalar.word, Scalar.bytes, Scalar.size, Width.bytes, Width.w32,
      cOut.valLt, cOut.slotEq]

/-- Proof obligations for a wide comparison targeting a non-slot destination. This is proof-only
evidence. -/
private structure WideCmpCopyReq (b : BinStart .w32) (ops : WideBinOps) : Prop where
  /-- the result type is boolean -/
  resBool : binResult b.op b.ty = .bool
  /-- the destination is `.wide`, `.pair`, or `.mem` -/
  destKind :
    (∃ lo hi, b.low.dest = .wide lo hi) ∨
      (∃ g, b.low.dest = .pair g) ∨ (∃ a o, b.low.dest = .mem a o)
  /-- the lowered continuation allocates a fresh slot, runs `binWideCmpCode`, and copies it -/
  rest :
    (do
          let t ← freshSlot
          let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
          let cp ← copy b.low.scope.width (.scalar .bool) (.word (.slot t)) b.low.dest
          pure (seqs [.tick 1, ops.c1, ops.c2, cmp, cp]))
        ops.m2 =
      .ok (b.low.code, b.low.after)

/-- A non-slot destination's read slots all lie below `ops.m2.nextSlot`. -/
private theorem wide_cmp_destReads_below {b : BinStart .w32} {ops : WideBinOps}
    (ready : StoreReady b.run b.low.scope ops.m2 b.st.tick ops.fst₂ (.scalar .bool) b.low.dest)
    (hDestKind :
      (∃ lo hi, b.low.dest = .wide lo hi) ∨
        (∃ g, b.low.dest = .pair g) ∨ (∃ a o, b.low.dest = .mem a o)) :
    ∀ k ∈ destReads b.low.dest, k < ops.m2.nextSlot := by
  intro k hk
  rcases hDestKind with ⟨lo, hi, hd⟩ | ⟨g, hd⟩ | ⟨a, o, hd⟩
  · rw [hd] at hk
    simp only [destReads] at hk
    exact absurd hk List.not_mem_nil
  · rw [hd] at hk
    simp only [destReads] at hk
    exact absurd hk List.not_mem_nil
  · have hSlot : k ∈ destSlots b.low.dest := by
      rw [hd] at hk ⊢
      simpa [destReads, destSlots] using hk
    exact (ready.dest.below k hSlot).1

/-- Intermediate comparison state for copying a wide comparison result to a non-slot
destination. This is data. -/
private structure WideCmpCopyState where
  /-- binary operation start context -/
  start : BinStart .w32
  /-- evaluated 64-bit operands -/
  ops : WideBinOps
  /-- allocator state after `binWideCmpCode` -/
  afterCmp : Alloc
  /-- lowered comparison statement -/
  cmp : Flat.Stmt
  /-- Flat state after `binWideCmpCode` -/
  afterState : Flat.State 32

/-- Build `CopyReady` for copying the fresh boolean slot produced by `binWideCmpCode` to a non-slot
destination. -/
private theorem wide_cmp_copyReady {s : WideCmpCopyState}
    (ready :
      StoreReady s.start.run s.start.low.scope s.ops.m2 s.start.st.tick s.ops.fst₂ (.scalar .bool)
        s.start.low.dest)
    (cOut :
      WideCmpOut s.start.run.flat { s.ops.m2 with nextSlot := s.ops.m2.nextSlot + 1 } s.afterCmp
        s.ops.m2.nextSlot s.cmp s.ops.fst₂ s.afterState s.start.val)
    (destReads_below : ∀ k ∈ destReads s.start.low.dest, k < s.ops.m2.nextSlot) :
    OnlyFresh s.ops.m2 s.ops.fst₂ s.afterState ∧
      CopyReady (width := .w32) (homeIn s.start.run s.start.low.scope) s.ops.m2 s.afterCmp
        s.afterState (.scalar .bool) (.scalar .bool (valNumber s.start.val))
        (.word (.slot s.ops.m2.nextSlot)) s.start.low.dest := by
  have fcmp : OnlyFresh s.ops.m2 s.ops.fst₂ s.afterState :=
    ⟨fun k hk =>
      cOut.slots k
        (by
          dsimp only
          omega)
        (by omega),
      cOut.dataAddr, cOut.mem, cOut.world, cOut.cost⟩
  refine ⟨fcmp, ?_⟩
  exact
    { grows := Nat.le_trans (Nat.le_succ _) cOut.slotsLe
      holds :=
        ⟨by simp [Ty.admits, Scalar.size, cOut.valLt], valNumber s.start.val, by
          simp [wordOf, Scalar.bytes, Width.bytes, Width.w32], by
          simp [Flat.Operand.eval, cOut.slotEq, Width.w32]⟩
      srcBelow := by
        have hS := cOut.slotsLe
        simp only [srcSlots, List.mem_singleton, forall_eq]
        dsimp only at hS
        omega
      destBelow := fun k hk =>
        Nat.lt_of_lt_of_le (destReads_below k hk) (Nat.le_trans (Nat.le_succ _) cOut.slotsLe)
      fits := ready.dest.fits
      room := fun a o hd pos => by
        have aBelow : a < s.ops.m2.nextSlot :=
          destReads_below a
            (by
              rw [hd]
              simp [destReads])
        rw [fcmp.slots a aBelow, fcmp.mem]
        have readyMem :
          StoreReady s.start.run s.start.low.scope s.ops.m2 s.start.st.tick s.ops.fst₂
            (.scalar .bool) (.mem a o) := by
          rw [← hd]
          exact ready
        exact DestOk.room readyMem pos
      pairApart := ⟨nofun, nofun, nofun⟩
      memApart := nofun }

/-- Wide comparison targeting a non-slot destination writes into a fresh slot and copies it. -/
private theorem bin_wide_cmp_copy {b : BinStart .w32} {ops : WideBinOps} (ok : BinStartOk b)
    (opsOk : WideBinOpsOk b ops) (req : WideCmpCopyReq b ops) :
    ∃ fuel,
      Finish b.run b.low.scope b.low.before b.chk.ty b.low.dest b.fst (.value b.val b.st.tick)
        (Flat.exec b.run.flat fuel b.low.code b.fst) := by
  have hAfterFresh := valFresh_bind_ok req.rest
  obtain ⟨cmp, a₁, hCmpStep⟩ := valBind_ok hAfterFresh
  obtain ⟨cp, a₂, hCpStep⟩ := valBind_ok hCmpStep.2
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 hCpStep.2
  subst hAfter
  simp only [seqs] at lowCode
  let m2' : Alloc := { ops.m2 with nextSlot := ops.m2.nextSlot + 1 }
  obtain ⟨st', cOut⟩ :=
    wideCmp_out (req := ⟨m2', a₁, ops.m2.nextSlot, cmp⟩) ok opsOk ⟨Nat.le_succ _, hCmpStep.1⟩
  have chkTy : b.chk.ty = some (.scalar .bool) := by
    rw [← req.resBool]
    exact ok.chkTy
  have gCmp :=
    grows_binWideCmpCode b.op b.ty ops.m2.nextSlot ops.alo ops.ahi ops.blo ops.bhi _ _ _ hCmpStep.1
  have gCp :=
    grows_copy b.low.scope.width (.scalar .bool) (.word (.slot ops.m2.nextSlot)) b.low.dest _ _ _
      hCpStep.1
  rw [← lowCode]
  refine
    ok.before.storesCharged chkTy opsOk.fresh
      ⟨opsOk.g1.trans opsOk.g2, (Alloc.Grows.bump ops.m2 1).trans (gCmp.trans gCp)⟩ (by simp)
      fun ready => ?_
  have hCpW :
    copy .w32 (.scalar .bool) (.word (.slot ops.m2.nextSlot)) b.low.dest a₁ =
      .ok (cp, b.low.after) := by
    have hScopeW := ok.before.inv.scopeWidth
    rw [hScopeW] at hCpStep
    exact hCpStep.1
  have destReads_below := wide_cmp_destReads_below ready req.destKind
  obtain ⟨fcmp, copyReady⟩ :=
    wide_cmp_copyReady (s := ⟨b, ops, a₁, cmp, st'⟩) ready cOut destReads_below
  obtain ⟨fst₃, charged, hCopy⟩ := copy_stored (ctx := b.run.flat) copyReady hCpW
  obtain ⟨wle, rcp, stored⟩ := hCopy
  have gw1 := opsOk.g1.work
  have gw2 := opsOk.g2.work
  have gwCmp := gCmp.work
  rw [cOut.valEq]
  exact
    ⟨fst₃, charged, by omega, opsOk.reach (cmp.seq cp) _ (cOut.reach.seq rcp),
      Stored.prefix fcmp destReads_below stored⟩

/-- A wide comparison on a 32-bit target simulates across all destination kinds. -/
private theorem bin_sim_wide_cmp {b : BinStart .w32} {ops : WideBinOps} (ok : BinStartOk b)
    (opsOk : WideBinOpsOk b ops) (hCmp : b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le)
    (rest :
      (match b.op with
          | .eq | .ne | .lt | .le =>
            match b.low.dest with
            | .none => pure (seqs [.tick 1, ops.c1, ops.c2])
            | .slot t => do
              let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
              pure (seqs [.tick 1, ops.c1, ops.c2, cmp])
            | _ => do
              let t ← freshSlot
              let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
              let cp ← copy b.low.scope.width (.scalar .bool) (.word (.slot t)) b.low.dest
              pure (seqs [.tick 1, ops.c1, ops.c2, cmp, cp])
          | _ => do
            let code ←
              toDestWide b.low.scope.width (.scalar b.ty) b.low.dest fun rlo rhi =>
                  binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi
            pure (seqs [.tick 1, ops.c1, ops.c2, code]))
          ops.m2 =
        .ok (b.low.code, b.low.after)) :
    ∃ fuel,
      Finish b.run b.low.scope b.low.before b.chk.ty b.low.dest b.fst (.value b.val b.st.tick)
        (Flat.exec b.run.flat fuel b.low.code b.fst) := by
  have hRes : binResult b.op b.ty = .bool := by rcases hCmp with h | h | h | h <;> rw [h] <;> rfl
  have restCmp :
    (match b.low.dest with
        | .none => pure (seqs [.tick 1, ops.c1, ops.c2])
        | .slot t => do
          let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
          pure (seqs [.tick 1, ops.c1, ops.c2, cmp])
        | _ => do
          let t ← freshSlot
          let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
          let cp ← copy b.low.scope.width (.scalar .bool) (.word (.slot t)) b.low.dest
          pure (seqs [.tick 1, ops.c1, ops.c2, cmp, cp]))
        ops.m2 =
      .ok (b.low.code, b.low.after) := by
    rcases hCmp with h | h | h | h <;> simp only [h] at rest ⊢ <;> exact rest
  cases hdest : b.low.dest with
  | none =>
    rw [hdest] at restCmp
    dsimp only at restCmp
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 restCmp
    simp only [seqs] at lowCode
    have chkTy : b.chk.ty = some (.scalar .bool) := by
      rw [← hRes]
      exact ok.chkTy
    rw [← hdest, ← lowCode]
    refine
      ok.before.stores chkTy opsOk.fresh
        ⟨opsOk.g1.trans opsOk.g2, by
          rw [← hAfter]
          exact Alloc.Grows.refl _⟩
        (by simp) fun _ => ?_
    rw [hdest]
    exact ⟨ops.fst₂, opsOk.reachPair, OnlyFresh.refl _ _⟩
  | slot t =>
    rw [hdest] at restCmp
    dsimp only at restCmp
    rw [← hdest]
    exact bin_wide_cmp_slot ok opsOk ⟨hRes, hdest, restCmp⟩
  | wide lo hi =>
    rw [hdest] at restCmp
    dsimp only at restCmp
    rw [← hdest] at restCmp ⊢
    exact bin_wide_cmp_copy ok opsOk ⟨hRes, .inl ⟨lo, hi, hdest⟩, restCmp⟩
  | pair g =>
    rw [hdest] at restCmp
    dsimp only at restCmp
    rw [← hdest] at restCmp ⊢
    exact bin_wide_cmp_copy ok opsOk ⟨hRes, .inr (.inl ⟨g, hdest⟩), restCmp⟩
  | mem a o =>
    rw [hdest] at restCmp
    dsimp only at restCmp
    rw [← hdest] at restCmp ⊢
    exact bin_wide_cmp_copy ok opsOk ⟨hRes, .inr (.inr ⟨a, o, hdest⟩), restCmp⟩

/-- Proving the `toDestWide_stored` obligation for a non-comparison 64-bit binary operation on a
32-bit target. -/
private theorem bin_wide_makes {b : BinStart .w32} {ops : WideBinOps} (ok : BinStartOk b)
    (opsOk : WideBinOpsOk b ops) (hne : b.op ≠ .eq ∧ b.op ≠ .ne ∧ b.op ≠ .lt ∧ b.op ≠ .le) :
    ∀ rlo rhi a₀ a₁ mc,
      ops.m2.nextSlot ≤ rlo →
        ops.m2.nextSlot ≤ rhi →
        rlo < a₀.nextSlot →
        rhi < a₀.nextSlot →
        rlo ≠ rhi →
        binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi a₀ = .ok (mc, a₁) →
        ∃ (fst' : Flat.State 32) (charged : Nat),
          WideOpStep b.run.flat a₀ a₁ mc rlo rhi (valNumber b.val) ops.fst₂ fst' charged := by
  intro rlo rhi a₀ a₁ mc hrlo_ge hrhi_ge hrlo_lt hrhi_lt hrNe hmc
  have aloB₀ : ∀ m ∈ operandSlots ops.alo, m < a₀.nextSlot := fun m hm =>
    Nat.lt_of_lt_of_le (opsOk.aloB m hm) (by omega)
  have ahiB₀ : ∀ m ∈ operandSlots ops.ahi, m < a₀.nextSlot := fun m hm =>
    Nat.lt_of_lt_of_le (opsOk.ahiB m hm) (by omega)
  have bloB₀ : ∀ m ∈ operandSlots ops.blo, m < a₀.nextSlot := fun m hm =>
    Nat.lt_of_lt_of_le (opsOk.bloB m hm) (by omega)
  have bhiB₀ : ∀ m ∈ operandSlots ops.bhi, m < a₀.nextSlot := fun m hm =>
    Nat.lt_of_lt_of_le (opsOk.bhiB m hm) (by omega)
  have rloNot :
    rlo ∉ operandSlots ops.alo ∧
      rlo ∉ operandSlots ops.ahi ∧ rlo ∉ operandSlots ops.blo ∧ rlo ∉ operandSlots ops.bhi :=
    ⟨fun h => by
      have := opsOk.aloB rlo h
      omega, fun h => by
      have := opsOk.ahiB rlo h
      omega, fun h => by
      have := opsOk.bloB rlo h
      omega, fun h => by
      have := opsOk.bhiB rlo h
      omega⟩
  have rhiNot :
    rhi ∉ operandSlots ops.alo ∧
      rhi ∉ operandSlots ops.ahi ∧ rhi ∉ operandSlots ops.blo ∧ rhi ∉ operandSlots ops.bhi :=
    ⟨fun h => by
      have := opsOk.aloB rhi h
      omega, fun h => by
      have := opsOk.ahiB rhi h
      omega, fun h => by
      have := opsOk.bloB rhi h
      omega, fun h => by
      have := opsOk.bhiB rhi h
      omega⟩
  obtain ⟨st', hOp⟩ :=
    binWideCode_reaches (ctx := b.run.flat) opsOk.ty64 hmc hrlo_lt hrhi_lt hrNe aloB₀ ahiB₀ bloB₀
      bhiB₀ rloNot rhiNot opsOk.lx64 opsOk.ly64 opsOk.halo opsOk.hahi opsOk.hblo opsOk.hbhi
      ok.applied hne
  revert hOp
  simp only [and_imp]
  intro an aw rmc hslots hda hmem hworld hcost hlo hhi
  refine
    ⟨{ st' with cost := ops.fst₂.cost }, a₁.work - a₀.work, an, by omega, ?_, hslots, hda, hmem,
      hworld, rfl, hlo, hhi⟩
  rcases st' with ⟨sf, sm, sw, sc⟩
  dsimp only at hcost ⊢
  subst hcost
  exact rmc

/-- A non-comparison 64-bit binary operation on a 32-bit target simulates via `toDestWide_stored`. -/
private theorem bin_sim_wide_arith {b : BinStart .w32} {ops : WideBinOps} (ok : BinStartOk b)
    (opsOk : WideBinOpsOk b ops) (hne : b.op ≠ .eq ∧ b.op ≠ .ne ∧ b.op ≠ .lt ∧ b.op ≠ .le)
    (rest :
      (do
            let code ←
              toDestWide b.low.scope.width (.scalar b.ty) b.low.dest fun rlo rhi =>
                  binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi
            pure (seqs [.tick 1, ops.c1, ops.c2, code]))
          ops.m2 =
        .ok (b.low.code, b.low.after)) :
    ∃ fuel,
      Finish b.run b.low.scope b.low.before b.chk.ty b.low.dest b.fst (.value b.val b.st.tick)
        (Flat.exec b.run.flat fuel b.low.code b.fst) := by
  have hRes : binResult b.op b.ty = b.ty := by
    cases hOp : b.op <;>
      first
      | rfl
      | ( exfalso
          simp [hOp] at hne)
  have chkTy : b.chk.ty = some (.scalar b.ty) := by
    rw [← hRes]
    exact ok.chkTy
  have vEq : b.val = .scalar b.ty (valNumber b.val) := by
    rw [← hRes]
    exact ok.vEq
  have vLt : valNumber b.val < b.ty.size .w32 := by
    rw [← hRes]
    exact ok.vLt
  obtain ⟨c3, m3, h3Step⟩ := valBind_ok rest
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h3Step.2
  subst hAfter
  simp only [seqs] at lowCode
  have g3 :=
    grows_toDestWide b.low.scope.width (.scalar b.ty) b.low.dest
      (fun rlo rhi => binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi)
      (fun rlo rhi => grows_binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi) _ _ _
      h3Step.1
  rw [← lowCode]
  refine
    ok.before.storesCharged chkTy opsOk.fresh ⟨opsOk.g1.trans opsOk.g2, g3⟩ (by simp) fun ready =>
      ?_
  have h3W :
    toDestWide .w32 (.scalar b.ty) b.low.dest
        (fun rlo rhi => binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi) ops.m2 =
      .ok (c3, b.low.after) := by
    have hScopeW := ok.before.inv.scopeWidth
    rw [hScopeW] at h3Step
    exact h3Step.1
  have hwide : Width.w32.bytes < b.ty.bytes .w32 := by
    rcases opsOk.ty64 with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have hadmits : Ty.admits .w32 (.scalar b.ty) (.scalar b.ty (valNumber b.val)) = true := by
    simp [Ty.admits, vLt]
  have hMakes := bin_wide_makes ok opsOk hne
  obtain ⟨fst₃, charged, hToDest⟩ :=
    toDestWide_stored ready hwide hadmits
      (fun rlo rhi a₀ a₁ mc h1 h2 h3 h4 h5 h6 =>
        let ⟨fst', ch, s⟩ := hMakes rlo rhi a₀ a₁ mc h1 h2 h3 h4 h5 h6
        ⟨fst', ch, s.slotsLe, s.workLe, s.reach, s.slots, s.dataAddr, s.mem, s.world, s.cost, s.lo,
          s.hi⟩)
      h3W
  obtain ⟨wle, reach₃, stored⟩ := hToDest
  have gw1 := opsOk.g1.work
  have gw2 := opsOk.g2.work
  rw [vEq]
  exact ⟨fst₃, charged, by omega, opsOk.reach c3 _ reach₃, stored⟩

/-- A word-sized binary operation simulates via `operands_reach` and `toDest_stored`. -/
private theorem bin_sim_narrow {b : BinStart width} (ok : BinStartOk b)
    (hsmall : b.ty.bytes width ≤ width.bytes)
    (hlow :
      (do
            let (c₁, a) ← atomOperand b.low.scope b.lhs
            let (c₂, bOp) ← atomOperand b.low.scope b.rhs
            let c₃ ←
              toDest b.low.scope.width (.scalar (binResult b.op b.ty)) b.low.dest fun t =>
                  binCode b.low.scope.width b.op b.ty t a bOp
            pure (seqs [.tick 1, c₁, c₂, c₃]))
          b.low.before =
        .ok (b.low.code, b.low.after)) :
    ∃ fuel,
      Finish b.run b.low.scope b.low.before b.chk.ty b.low.dest b.fst (.value b.val b.st.tick)
        (Flat.exec b.run.flat fuel b.low.code b.fst) := by
  obtain ⟨r1, m₁, h1Step⟩ := valBind_ok hlow
  obtain ⟨r2, m₂, h2Step⟩ := valBind_ok h1Step.2
  obtain ⟨c₃, m₃, h3Step⟩ := valBind_ok h2Step.2
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h3Step.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨fst₂, ops⟩ := operands_reach ok.before.inv.tick h1Step.1 h2Step.1 ok.hx ok.hy
  have makes :
    ∀ t,
      Reaches b.run.flat (binCode width b.op b.ty t r1.2 r2.2) fst₂
        { fst₂ with
          frame :=
            fst₂.frame.set t
              (BitVec.ofNat width.bits ((binResult b.op b.ty).word width (valNumber b.val))) } :=
    fun t =>
    binCode_reaches ⟨b.run.flat, fst₂, b.op, b.ty, b.x, b.y, t, r1.2, r2.2, b.val⟩
      ⟨hsmall, ops.operands.first, ops.operands.second, ok.ltx, ok.lty, ok.applied⟩
  have hResSmall : (binResult b.op b.ty).bytes width ≤ width.bytes := by
    rcases width.valid with hw | hw <;> cases b.op <;>
      simp [binResult, Scalar.bytes, Width.bytes, hw] <;>
      simpa [Scalar.bytes, Width.bytes, hw] using hsmall
  rw [← lowCode]
  refine
    ok.before.stores ok.chkTy ops.operands.fresh
      ⟨(valGrows_atomOperand h1Step.1).trans (valGrows_atomOperand h2Step.1),
        grows_toDest b.low.scope.width (.scalar (binResult b.op b.ty)) b.low.dest _ m₂ c₃
          b.low.after h3Step.1⟩
      (by simp) fun ready => ?_
  have h3W :
    toDest width (.scalar (binResult b.op b.ty)) b.low.dest
        (fun t => binCode width b.op b.ty t r1.2 r2.2) m₂ =
      .ok (c₃, b.low.after) := by
    have hScopeW := ok.before.inv.scopeWidth
    rw [hScopeW] at h3Step
    exact h3Step.1
  obtain ⟨fst₃, reach₃, stored⟩ :=
    toDest_stored ready (word := (binResult b.op b.ty).word width (valNumber b.val)) (v :=
      .scalar (binResult b.op b.ty) (valNumber b.val)) (by simp [Ty.admits, ok.vLt])
      (by simp [wordOf, hResSmall]) makes h3W
  rw [ok.vEq]
  exact ⟨fst₃, ops.seqCont c₃ fst₃ reach₃, stored⟩

/-- A 64-bit binary operation on a 32-bit target simulates by dispatching to comparison or
arithmetic lowering. -/
private theorem bin_sim_wide {b : BinStart .w32} (ok : BinStartOk b)
    (hty64 : b.ty = .u64 ∨ b.ty = .i64) (hwide : Width.w32.bytes < b.ty.bytes .w32) :
    ∃ fuel,
      Finish b.run b.low.scope b.low.before b.chk.ty b.low.dest b.fst (.value b.val b.st.tick)
        (Flat.exec b.run.flat fuel b.low.code b.fst) := by
  have hlow := ok.before.lowered
  rw [lowerExp_bin] at hlow
  delta Millipede.Lower.lowerBin at hlow
  have hwideS : b.low.scope.width.bytes < b.ty.bytes b.low.scope.width := by
    rw [ok.before.inv.scopeWidth]
    exact hwide
  simp only [hwideS, ↓reduceIte] at hlow
  obtain ⟨res1, m1, h1Step⟩ := valBind_ok hlow
  obtain ⟨res2, m2, h2Step⟩ := valBind_ok h1Step.2
  obtain ⟨fst₂, opsOk⟩ := eval_wide_bin_ops (raw := ⟨res1, m1, res2, m2⟩) ok hty64 h1Step.1 h2Step.1
  by_cases hcmp : b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le
  · exact bin_sim_wide_cmp ok opsOk hcmp h2Step.2
  · have hne : b.op ≠ .eq ∧ b.op ≠ .ne ∧ b.op ≠ .lt ∧ b.op ≠ .le := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply hcmp <;> simp [heq]
    have restArith :
      (do
            let code ←
              toDestWide b.low.scope.width (.scalar b.ty) b.low.dest fun rlo rhi =>
                  binWideCode b.op b.ty rlo rhi res1.2.1 res1.2.2 res2.2.1 res2.2.2
            pure (seqs [.tick 1, res1.1, res2.1, code]))
          m2 =
        .ok (b.low.code, b.low.after) := by
      have hRest := h2Step.2
      cases hOp : b.op <;> simp only [hOp] at hcmp hRest ⊢
      all_goals
        first
        | exact hRest
        | exact absurd (by decide) hcmp
    exact bin_sim_wide_arith ok opsOk hne restArith

/-- A binary operation simulates: its code computes the Core result, and `toDest` stores it. -/
public theorem bin_sim (width : Width) (op : Core.BinOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.bin op ty lhs rhs) := by
  intro run low chk st fst out before eval
  have chkTy := bin_sim_chkTy before
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  obtain ⟨x, y, hBoth⟩ := evalScalar_both eval
  obtain ⟨val, applied, rfl⟩ := Option.map_eq_some_iff.1 hBoth.applied
  have inv := before.inv.tick
  have ltx := inv.atom_lt (Atom.evalScalar_eval hBoth.lhs)
  have lty := inv.atom_lt (Atom.evalScalar_eval hBoth.rhs)
  obtain ⟨vEq, vLt⟩ := BinOp.apply_fits applied ltx lty
  let b : BinStart width := ⟨run, low, chk, op, ty, lhs, rhs, st, fst, x, y, val⟩
  have ok : BinStartOk b := ⟨before, chkTy, hBoth.lhs, hBoth.rhs, applied, ltx, lty, vEq, vLt⟩
  by_cases hwide : width.bytes < ty.bytes width
  · have hw32 : width = .w32 := by
      rcases width.valid with hw | hw
      · cases width
        simp only at hw
        subst hw
        rfl
      · exfalso
        cases ty <;> simp [Scalar.bytes, Width.bytes, hw] at hwide <;> omega
    have hty64 : ty = .u64 ∨ ty = .i64 := by
      cases ty <;> simp [Scalar.bytes, Width.bytes, Width.w32, hw32] at hwide ⊢
    subst hw32
    exact bin_sim_wide ok hty64 hwide
  · have hsmall : ty.bytes width ≤ width.bytes := Nat.le_of_not_lt hwide
    have hlow := before.lowered
    rw [lowerExp_bin] at hlow
    delta Millipede.Lower.lowerBin at hlow
    have hwideS : ¬low.scope.width.bytes < ty.bytes low.scope.width := by
      rw [before.inv.scopeWidth]
      exact hwide
    simp only [hwideS, ↓reduceIte] at hlow
    have hNarrow :
      (do
            let (c₁, a) ← atomOperand low.scope lhs
            let (c₂, bOp) ← atomOperand low.scope rhs
            let c₃ ←
              toDest low.scope.width (.scalar (binResult op ty)) low.dest fun t =>
                  binCode low.scope.width op ty t a bOp
            pure (seqs [.tick 1, c₁, c₂, c₃]))
          low.before =
        .ok (low.code, low.after) := by
      cases op <;> exact hlow
    exact bin_sim_narrow ok hsmall hNarrow

/-! ## Unary operations -/

/-- The scalar type of a unary operation's result. -/
private def unResult (op : Core.UnOp) (ty : Scalar) : Scalar :=
  match op with
  | .not => ty
  | .toU64 => .u64
  | .toU8 | .toU8W => .u8
  | .toUsize => .usize
  | .conv target | .convW target => target

/-- The Flat code of a unary operation into slot `t`, as `lower` writes it. -/
private def unMake (width : Width) (op : Core.UnOp) (ty : Scalar) (a : Flat.Operand) (t : Nat) :
    Flat.Stmt :=
  match op, ty with
  | .not, .bool => .bin t .bxor a (.imm 1)
  | .not, s => .bin t .bxor a (.imm (s.word width (s.size width - 1)))
  | .toU8W, _ => .bin t .band a (.imm 255)
  | .toU64, .i32 | .toUsize, .i32 =>
    if width.bits = 64 then .bin t .band a (.imm u32Mask) else .mov t a
  | .convW target, _ => convWNarrow width target t a
  | _, _ => .mov t a

private theorem unMake_convW (width : Width) (target ty : Scalar) (a : Flat.Operand) (t : Nat) :
    unMake width (.convW target) ty a t =
      if target.bytes width < width.bytes then
        if target.signed then .seq (.mov t a) (canonOf width target t)
        else .bin t .band a (.imm (target.size width - 1))
      else .mov t a := by
  cases ty <;> rfl

/-- Complementing the low `k` bits of a word below `2 ^ k` subtracts it from `2 ^ k - 1`. -/
private theorem xor_mask {w k x : Nat} (hk : k ≤ w) (lt : x < 2 ^ k) :
    BitVec.ofNat w x ^^^ BitVec.ofNat w (2 ^ k - 1) = BitVec.ofNat w (2 ^ k - 1 - x) := by
  have := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat k x))
  have pow := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_not,
    Nat.mod_eq_of_lt lt] at this
  exact
    BitVec.eq_of_toNat_eq
      (by
        simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ w by omega),
          Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ w by omega), this,
          Nat.mod_eq_of_lt (show 2 ^ k - 1 - x < 2 ^ w by omega)])

/-- A binary instruction whose operation gives the word `v` sets its destination to `v`. -/
-- readability-allow: binders (public LowerSimValueProofs API called by LowerSimPlace)
public theorem Reaches.bin_to {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w} {t : Nat}
    {op : Flat.BinOp} {lhs rhs : Flat.Operand} {v : Word w}
    (h : op.eval (lhs.eval st.frame) (rhs.eval st.frame) = v) :
    Reaches ctx (.bin t op lhs rhs) st { st with frame := st.frame.set t v } := by
  rw [← h]
  exact Reaches.bin st t op lhs rhs

/-- Premises for narrowing-to-wide integer conversion value analysis on 32-bit targets. This is
proof-only evidence. -/
private structure NarrowToWideIn (ty target : Scalar) (x : Nat) (v : Val) : Prop where
  /-- target is a 64-bit scalar -/
  targetWide : target = .u64 ∨ target = .i64
  /-- source is not a 64-bit scalar -/
  srcNarrow : ty ≠ .u64 ∧ ty ≠ .i64
  /-- input fits in `ty` -/
  xLt : x < ty.size .w32
  /-- output equals the converted scalar -/
  valEq : v = .scalar target (Scalar.ofInt .w32 target (Scalar.toInt .w32 ty x))

/-- Value characterization of a narrow-to-wide integer conversion on a 32-bit target. This is
proof-only evidence. -/
private structure NarrowToWideOut (ty target : Scalar) (x : Nat) (v : Val) (n : Nat) : Prop where
  /-- output value equals `.scalar target n` -/
  valEq : v = .scalar target n
  /-- numeric result fits in `target` -/
  nLt : n < target.size .w32
  /-- sign-extension for `i32`, zero-extension for all other narrow scalars -/
  cases :
    (ty = .i32 ∧ (x < 2 ^ 31 ∧ n = x ∨ 2 ^ 31 ≤ x ∧ n = 2 ^ 64 - 2 ^ 32 + x)) ∨
      (ty ≠ .i32 ∧ n = x ∧ x < 2 ^ 32)

/-- Converting a narrow scalar to a 64-bit scalar on 32-bit targets sign-extends `i32` and
zero-extends every other narrow scalar. -/
private theorem un_narrow_to_wide_val {ty target : Scalar} {x : Nat} {v : Val}
    (inp : NarrowToWideIn ty target x v) : ∃ n, NarrowToWideOut ty target x v n := by
  have hx := inp.xLt
  have hty := inp.srcNarrow
  have hv := inp.valEq
  have hx32 : x < 2 ^ 32 := by cases ty <;> simp_all [Scalar.size, Width.w32] <;> omega
  rcases inp.targetWide with rfl | rfl <;>
    cases ty with
    | u64
    | i64 => simp at hty
    | i32 =>
      simp only [Scalar.size] at hx
      by_cases hlt : x < 2 ^ 31
      · refine
          ⟨x, ?_, by
            simp [Scalar.size]
            omega, .inl ⟨rfl, .inl ⟨hlt, rfl⟩⟩⟩
        rw [hv]
        simp only [Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
          show ¬2 ^ 32 ≤ 2 * x by omega, decide_false]
        simp
        omega
      · refine
          ⟨2 ^ 64 - 2 ^ 32 + x, ?_, by
            simp [Scalar.size]
            omega, .inl ⟨rfl, .inr ⟨by omega, rfl⟩⟩⟩
        rw [hv]
        simp only [Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
          show 2 ^ 32 ≤ 2 * x by omega, decide_true, Bool.true_and, ↓reduceIte]
        congr 2
        omega
    | u8
    | u32
    | usize
    | bool =>
      refine
        ⟨x, ?_, by
          simp [Scalar.size]
          omega, .inr ⟨by decide, rfl, hx32⟩⟩
      rw [hv]
      simp only [Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      first
      | ( rw [Int.emod_eq_of_lt (by omega) (by omega)]
          rfl)
      | ( simp
          omega)

/-- Complementing an `Int32`'s word gives the word of its complement on 64-bit. -/
private theorem not_i32 {x : Nat} (hx : x < 2 ^ 32) :
    BitVec.ofNat 64 (Scalar.word .w64 .i32 x) ^^^
        BitVec.ofNat 64 (Scalar.word .w64 .i32 (2 ^ 32 - 1)) =
      BitVec.ofNat 64 (Scalar.word .w64 .i32 (2 ^ 32 - 1 - x)) := by
  have :=
    congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 64 (Scalar.word .w64 .i32 x)))
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_not] at this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat] at this ⊢
  rw [show Scalar.word .w64 .i32 (2 ^ 32 - 1) = 2 ^ 64 - 1 from rfl,
    show (2 ^ 64 - 1 : Nat) % 2 ^ 64 = 2 ^ 64 - 1 from rfl, this]
  dsimp only [Width.w64]
  simp only [Scalar.word]
  split <;> split <;> omega

/-- The low 32 bits of any 64-bit scalar word equal the input modulo `2 ^ 32`. -/
private theorem word_w64_mod32 (ty : Scalar) (x : Nat) : ty.word .w64 x % 2 ^ 32 = x % 2 ^ 32 := by
  cases ty <;> dsimp only [Width.w64, Scalar.word, Width.bits]
  all_goals
    first
    | rfl
    | ( split
        · rfl
        · rw [Nat.add_mod, show (2 ^ 64 - 2 ^ 32 : Nat) % 2 ^ 32 = 0 by decide, Nat.add_zero,
            Nat.mod_mod])

/-- Execution state for a word-sized unary operation on an evaluated operand. This is data. -/
private structure UnExecState (bits : Nat) where
  /-- the Flat execution context -/
  ctx : Flat.Ctx bits
  /-- the starting Flat state -/
  st : Flat.State bits
  /-- the Flat operand holding the input word -/
  operand : Flat.Operand
  /-- the input scalar's natural value -/
  x : Nat
  /-- the Core result value -/
  val : Val

/-- Proof obligations for a word-sized unary operation. This is proof-only evidence. -/
private structure UnReachesReady {width : Width} (env : UnExecState width.bits) (op : Core.UnOp)
    (ty : Scalar) : Prop where
  /-- the input scalar fits in one machine word -/
  inSmall : ty.bytes width ≤ width.bytes
  /-- the result scalar fits in one machine word -/
  outSmall : (unResult op ty).bytes width ≤ width.bytes
  /-- the operand holds the input scalar's word -/
  opWord : env.operand.eval env.st.frame = BitVec.ofNat width.bits (ty.word width env.x)
  /-- the input value fits in `ty` -/
  xLt : env.x < ty.size width
  /-- Core's unary operator yields `env.val` -/
  applied : op.apply width ty env.x = some env.val

/-- Statement proved by `un_reaches` and its per-width helpers. -/
private def UnReachesGoal {width : Width} (env : UnExecState width.bits) (op : Core.UnOp)
    (ty : Scalar) : Prop :=
  env.val = .scalar (unResult op ty) (valNumber env.val) ∧
    valNumber env.val < (unResult op ty).size width ∧
    ∀ t,
      Reaches env.ctx (unMake width op ty env.operand t) env.st
        { env.st with
          frame :=
            env.st.frame.set t
              (BitVec.ofNat width.bits ((unResult op ty).word width (valNumber env.val))) }

/-- Every scalar's 32-bit word is its value itself. -/
private theorem word_w32_eq (s : Scalar) (n : Nat) : s.word .w32 n = n := by
  cases s <;> simp [Scalar.word, Width.w32]

/-- A 64-bit word of a number below `2 ^ 32` is either the number itself or its 64-bit sign
extension for `i32`. -/
private theorem word_w64_of_lt32 (s : Scalar) (n : Nat) (hn : n < 2 ^ 32) :
    s.word .w64 n = n ∨ s = .i32 ∧ 2 ^ 31 ≤ n ∧ s.word .w64 n = 2 ^ 64 - 2 ^ 32 + n := by
  cases s <;> dsimp only [Width.w64, Scalar.word, Width.bits]
  all_goals
    first
    | exact Or.inl rfl
    | ( split
        · exact Or.inl rfl
        · exact
            Or.inr
              ⟨rfl, by omega, by
                have h4 : (2 ^ 64 - 2 ^ 32 : Nat) = 18446744069414584320 := by decide
                omega⟩)

/-- Named outcome of `Core.UnOp.conv_word`. This is proof-only evidence. -/
private structure ConvWordOut (width : Width) (target ty : Scalar) (x y : Nat) (val : Val) :
    Prop where
  /-- converted value equals `.scalar target y` -/
  valEq : val = .scalar target y
  /-- `y` fits in `target` -/
  lt : y < target.size width
  /-- 64-bit word representation is preserved -/
  wordEq : target.word .w64 y = ty.word .w64 x

/-- `Core.UnOp.conv_word` produces a named `ConvWordOut` bundle. -/
private theorem conv_word_out {width : Width} {target ty : Scalar} {x : Nat} {val : Val}
    (h : (Core.UnOp.conv target).apply width ty x = some val) (hx : x < ty.size width) :
    ∃ y, ConvWordOut width target ty x y val := by
  obtain ⟨y, hConv⟩ := Core.UnOp.conv_word h hx
  obtain ⟨hvEq, lt, wy⟩ := hConv
  exact ⟨y, hvEq, lt, wy⟩

/-- Narrow `.conv` on 32-bit targets preserves the numeric word. -/
private theorem un_reaches_w32_conv {env : UnExecState 32} {target ty : Scalar}
    (ready : UnReachesReady (width := ⟨32, .inl rfl⟩) env (.conv target) ty) :
    UnReachesGoal (width := ⟨32, .inl rfl⟩) env (.conv target) ty := by
  have inSmall := ready.inSmall
  have outSmall := ready.outSmall
  have hx := ready.xLt
  have hty_ne : ty ≠ .u64 ∧ ty ≠ .i64 := by
    cases ty <;> simp [Scalar.bytes, Width.bytes] at inSmall <;> exact ⟨by decide, by decide⟩
  have hout_ne : target ≠ .u64 ∧ target ≠ .i64 :=
    ⟨fun eq => by
      rw [eq] at outSmall
      simp [unResult, Scalar.bytes, Width.bytes] at outSmall, fun eq => by
      rw [eq] at outSmall
      simp [unResult, Scalar.bytes, Width.bytes] at outSmall⟩
  have wl : env.x < 2 ^ 32 := by
    cases ty <;> simp [Scalar.size] at hx <;>
      first
      | omega
      | exact absurd rfl hty_ne.1
      | exact absurd rfl hty_ne.2
  obtain ⟨y, cw⟩ := conv_word_out ready.applied hx
  have hne_lt : y < 2 ^ 32 := by
    have lt := cw.lt
    cases target <;> simp [Scalar.size] at lt <;>
      first
      | omega
      | exact absurd rfl hout_ne.1
      | exact absurd rfl hout_ne.2
  have hyx : y = env.x := by
    have wy := cw.wordEq
    rcases word_w64_of_lt32 target y hne_lt with h1 | ⟨rfl, h1a, h1b⟩ <;>
      rcases word_w64_of_lt32 ty env.x wl with h2 | ⟨rfl, h2a, h2b⟩
    · rw [h1, h2] at wy
      omega
    · rw [h1, h2b] at wy
      omega
    · rw [h1b, h2] at wy
      omega
    · rw [h1b, h2b] at wy
      omega
  refine
    ⟨by simp [unResult, cw.valEq, valNumber], by simpa [unResult, cw.valEq, valNumber] using cw.lt,
      fun t => ?_⟩
  have ha' : env.operand.eval env.st.frame = BitVec.ofNat 32 env.x := by
    simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
  simp only [unMake, unResult, cw.valEq, valNumber, show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl,
    word_w32_eq, hyx]
  rw [← ha']
  exact Reaches.mov _ t env.operand

/-- Narrow `.convW` on 32-bit targets masks to 8 bits for `u8` and moves directly for 32-bit
targets. -/
private theorem un_reaches_w32_convW {env : UnExecState 32} {target ty : Scalar}
    (ready : UnReachesReady (width := ⟨32, .inl rfl⟩) env (.convW target) ty) :
    UnReachesGoal (width := ⟨32, .inl rfl⟩) env (.convW target) ty := by
  have inSmall := ready.inSmall
  have outSmall := ready.outSmall
  have hx := ready.xLt
  have h := ready.applied
  have hty_ne : ty ≠ .u64 ∧ ty ≠ .i64 := by
    cases ty <;> simp [Scalar.bytes, Width.bytes] at inSmall <;> exact ⟨by decide, by decide⟩
  have hout_ne : target ≠ .u64 ∧ target ≠ .i64 :=
    ⟨fun eq => by
      rw [eq] at outSmall
      simp [unResult, Scalar.bytes, Width.bytes] at outSmall, fun eq => by
      rw [eq] at outSmall
      simp [unResult, Scalar.bytes, Width.bytes] at outSmall⟩
  have wl : env.x < 2 ^ 32 := by
    cases ty <;> simp [Scalar.size] at hx <;>
      first
      | omega
      | exact absurd rfl hty_ne.1
      | exact absurd rfl hty_ne.2
  have ht : target.hasWrap = true := by
    simp only [Core.UnOp.apply, Bool.and_eq_true] at h
    split at h <;>
      first
      | exact ‹_ ∧ _›.2
      | cases h
  have hvEq := Core.UnOp.convW_number h
  have hmod32 : Scalar.word .w64 ty env.x % 2 ^ 32 = env.x := by
    rw [word_w64_mod32, Nat.mod_eq_of_lt wl]
  have ha' : env.operand.eval env.st.frame = BitVec.ofNat 32 env.x := by
    simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
  cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
    try (
        exfalso
        first
        | exact hout_ne.1 rfl
        | exact hout_ne.2 rfl)
  · refine ⟨by simp [hvEq, unResult, valNumber], ?_, fun t => ?_⟩
    · simp only [hvEq, unResult, valNumber, Scalar.size]
      exact Nat.mod_lt _ (by decide)
    · simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
        Scalar.signed, show 1 < 4 by decide, ↓reduceIte, Bool.false_eq_true,
        show ∀ n, Scalar.word ⟨32, .inl rfl⟩ .u8 n = n from fun _ => rfl]
      refine Reaches.bin_to ?_
      simp only [Operand.eval_imm, ha', Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wl]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 256 < 2 ^ 32)),
        Nat.mod_eq_of_lt (by decide : 2 ^ 8 - 1 < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod, ←
        Nat.mod_mod_of_dvd (Scalar.word Width.w64 ty env.x) (by decide : 256 ∣ 2 ^ 32), hmod32]
  all_goals
    refine
      ⟨by simp [hvEq, unResult, valNumber], by
        simp [hvEq, unResult, valNumber, Scalar.size, hmod32, wl], fun t => ?_⟩
    simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      hmod32, show ¬4 < 4 by decide, ↓reduceIte,
      show ∀ s n, Scalar.word ⟨32, .inl rfl⟩ s n = n from fun s n => word_w32_eq s n]
    rw [← ha']
    exact Reaches.mov _ t env.operand

/-- Word-sized unary operations on 32-bit targets satisfy `UnReachesGoal`. -/
private theorem un_reaches_w32 {env : UnExecState 32} {op : Core.UnOp} {ty : Scalar}
    (ready : UnReachesReady (width := ⟨32, .inl rfl⟩) env op ty) :
    UnReachesGoal (width := ⟨32, .inl rfl⟩) env op ty := by
  cases op with
  | conv target => exact un_reaches_w32_conv ready
  | convW target => exact un_reaches_w32_convW ready
  | toU64 =>
    have outSmall := ready.outSmall
    simp [unResult, Scalar.bytes, Width.bytes] at outSmall
  | not
  | toU8
  | toU8W
  | toUsize =>
    have inSmall := ready.inSmall
    have ha : env.operand.eval env.st.frame = BitVec.ofNat 32 env.x := by
      simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
    have hx := ready.xLt
    have h := ready.applied
    have e₃ :
      env.x < 2 → BitVec.ofNat 32 env.x ^^^ BitVec.ofNat 32 1 = BitVec.ofNat 32 (1 - env.x) :=
      fun lt => by rcases (show env.x = 0 ∨ env.x = 1 by omega) with h0 | h0 <;> simp [h0]
    cases ty
    case u64 | i64 => simp [Scalar.bytes, Width.bytes] at inSmall
    all_goals simp only [Core.UnOp.apply, reduceCtorEq] at h
    all_goals try split at h
    all_goals try simp only [reduceCtorEq] at h
    all_goals
      have hvEq : env.val = _ := (Option.some.inj h).symm
      refine
        ⟨by simp [hvEq, unResult, valNumber], by
          simp only [hvEq, unResult, valNumber, Scalar.size] at hx ⊢
          omega, fun t => by
          simp only [hvEq, unResult, valNumber, unMake,
            show ∀ s n, Scalar.word ⟨32, .inl rfl⟩ s n = n from fun s n => word_w32_eq s n]
          simp only [Scalar.size] at hx
          first
          | ( rw [← ha]
              exact Reaches.mov _ t env.operand)
          |
            exact
              Reaches.bin_to
                (by
                  simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
                  first
                  | exact xor_mask (w := 32) (k := 8) (by omega) hx
                  | exact xor_mask (w := 32) (k := 32) (by omega) hx
                  | exact e₃ hx
                  | exact mask_ofNat (w := 32) env.x 8 (by omega))⟩

/-- Wrapping conversions `.convW` on 64-bit targets satisfy `UnReachesGoal`. -/
private theorem un_reaches_w64_convW {env : UnExecState 64} {target ty : Scalar}
    (ready : UnReachesReady (width := ⟨64, .inr rfl⟩) env (.convW target) ty) :
    UnReachesGoal (width := ⟨64, .inr rfl⟩) env (.convW target) ty := by
  have ha : env.operand.eval env.st.frame = BitVec.ofNat 64 (ty.word .w64 env.x) := ready.opWord
  have hx := ready.xLt
  have h := ready.applied
  have wl : ty.word .w64 env.x < 2 ^ 64 := Scalar.word_lt hx
  have ht : target.hasWrap = true := by
    simp only [Core.UnOp.apply, Bool.and_eq_true] at h
    split at h <;>
      first
      | exact ‹_ ∧ _›.2
      | cases h
  have hvEq := Core.UnOp.convW_number h
  cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
    refine
      ⟨by simp [hvEq, unResult, valNumber], by
        simp [hvEq, unResult, valNumber, Scalar.size]
        exact Nat.mod_lt _ (by decide), fun t => ?_⟩
  · simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      show ¬8 < 8 by decide, ↓reduceIte,
      show ∀ n, Scalar.word ⟨64, .inr rfl⟩ .u64 n = n from fun _ => rfl, Nat.mod_eq_of_lt wl]
    rw [← ha]
    exact Reaches.mov _ t env.operand
  · simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 1 < 8 by decide, ↓reduceIte, Bool.false_eq_true,
      show ∀ n, Scalar.word ⟨64, .inr rfl⟩ .u8 n = n from fun _ => rfl]
    refine Reaches.bin_to ?_
    simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
    exact mask_ofNat (w := 64) _ 8 (by omega)
  · simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      show ¬8 < 8 by decide, ↓reduceIte,
      show ∀ n, Scalar.word ⟨64, .inr rfl⟩ .i64 n = n from fun _ => rfl, Nat.mod_eq_of_lt wl]
    rw [← ha]
    exact Reaches.mov _ t env.operand
  · simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 4 < 8 by decide, ↓reduceIte, Bool.false_eq_true,
      show ∀ n, Scalar.word ⟨64, .inr rfl⟩ .u32 n = n from fun _ => rfl]
    refine Reaches.bin_to ?_
    simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
    exact mask_ofNat (w := 64) _ 32 (by omega)
  · simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 4 < 8 by decide, ↓reduceIte]
    refine (Reaches.mov (ctx := env.ctx) env.st t env.operand).seq ⟨2, ?_⟩
    have mod32 : ty.word .w64 env.x % 2 ^ 32 = env.x % 2 ^ 32 := word_w64_mod32 ty env.x
    rw [exec_canonOf_word (width := ⟨64, .inr rfl⟩) env.ctx 0 .i32 t (env.x % 2 ^ 32) _
        (by simp [ha, Scalar.bytes, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), mod32])]
    simp [Frame.set_set, mod32]

/-- Unary operations other than `conv` and `convW` on `i32` for 64-bit targets satisfy
`UnReachesGoal`. -/
private theorem un_reaches_w64_i32 {env : UnExecState 64} {op : Core.UnOp}
    (ready : UnReachesReady (width := ⟨64, .inr rfl⟩) env op .i32)
    (hNotConv : (∀ t, op ≠ .conv t) ∧ (∀ t, op ≠ .convW t)) :
    UnReachesGoal (width := ⟨64, .inr rfl⟩) env op .i32 := by
  have ha : env.operand.eval env.st.frame = BitVec.ofNat 64 (Scalar.word .w64 .i32 env.x) :=
    ready.opWord
  have hx := ready.xLt
  have h := ready.applied
  cases op with
  | conv t => exact absurd rfl (hNotConv.1 t)
  | convW t => exact absurd rfl (hNotConv.2 t)
  | not =>
    have hvEq : env.val = _ := (Option.some.inj h).symm
    simp only [Scalar.size] at hx
    refine
      ⟨by simp [hvEq, unResult, valNumber], by
        simp only [hvEq, valNumber, unResult, Scalar.size]
        omega, fun t => ?_⟩
    simp only [hvEq, unMake, unResult, valNumber]
    refine Reaches.bin_to ?_
    simpa only [Operand.eval_imm, ha, Flat.BinOp.eval, Scalar.size,
      show (⟨64, .inr rfl⟩ : Width) = .w64 from rfl] using not_i32 hx
  | toU64
  | toUsize
  | toU8W =>
    simp only [Core.UnOp.apply] at h
    (try split at h) <;> (try cases h)
    have hvEq : env.val = _ := (Option.some.inj h).symm
    simp only [Scalar.size] at hx
    refine
      ⟨by simp [hvEq, unResult, valNumber], by
        simp only [hvEq, valNumber, unResult, Scalar.size]
        omega, fun t => ?_⟩
    simp only [hvEq, unMake, unResult, valNumber, ↓reduceIte]
    refine Reaches.bin_to ?_
    simp only [Operand.eval_imm, ha, Flat.BinOp.eval, Scalar.word, u32Mask,
      show Width.w64.bits = 64 from rfl]
    first
    | rw [mask_ofNat (w := 64) _ 32 (by omega)]
    | rw [mask_ofNat (w := 64) _ 8 (by omega)]
    congr 1
    split <;> omega
  | toU8 =>
    simp only [Core.UnOp.apply] at h
    split at h <;> (try cases h)
    rename_i lt
    have hvEq : env.val = _ := (Option.some.inj h).symm
    refine
      ⟨by simp [hvEq, unResult, valNumber], by simp [hvEq, valNumber, unResult, Scalar.size, lt],
        fun t => ?_⟩
    simp only [hvEq, unMake, unResult, valNumber]
    have hmov := Reaches.mov (ctx := env.ctx) env.st t env.operand
    rw [ha] at hmov
    simp only [Scalar.word, show env.x < 2 ^ 31 by omega, ↓reduceIte] at hmov
    exact hmov

/-- Word-sized unary operations on 64-bit targets satisfy `UnReachesGoal`. -/
private theorem un_reaches_w64 {env : UnExecState 64} {op : Core.UnOp} {ty : Scalar}
    (ready : UnReachesReady (width := ⟨64, .inr rfl⟩) env op ty) :
    UnReachesGoal (width := ⟨64, .inr rfl⟩) env op ty := by
  cases op with
  | conv target =>
    obtain ⟨y, cw⟩ := conv_word_out ready.applied ready.xLt
    refine
      ⟨by simp [unResult, cw.valEq, valNumber], by
        simpa [unResult, cw.valEq, valNumber] using cw.lt, fun t => ?_⟩
    have h_wy : target.word ⟨64, .inr rfl⟩ y = ty.word ⟨64, .inr rfl⟩ env.x := cw.wordEq
    simp only [unMake, unResult, cw.valEq, valNumber, h_wy]
    rw [← ready.opWord]
    exact Reaches.mov _ t env.operand
  | convW target => exact un_reaches_w64_convW ready
  | not
  | toU64
  | toU8
  | toU8W
  | toUsize =>
    cases ty with
    | i32 => exact un_reaches_w64_i32 ready ⟨fun _ => nofun, fun _ => nofun⟩
    | u8
    | u32
    | u64
    | i64
    | usize
    | bool =>
      have ha : env.operand.eval env.st.frame = BitVec.ofNat 64 env.x := by
        simpa [Scalar.word] using ready.opWord
      have hx := ready.xLt
      have h := ready.applied
      have e₃ :
        env.x < 2 → BitVec.ofNat 64 env.x ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (1 - env.x) :=
        fun lt => by rcases (show env.x = 0 ∨ env.x = 1 by omega) with h0 | h0 <;> simp [h0]
      simp only [Core.UnOp.apply, reduceCtorEq] at h
      all_goals try split at h
      all_goals try simp only [reduceCtorEq] at h
      all_goals
        have hvEq : env.val = _ := (Option.some.inj h).symm
        refine
          ⟨by simp [hvEq, unResult, valNumber], by
            simp only [hvEq, unResult, valNumber, Scalar.size] at hx ⊢
            omega, fun t => by
            simp only [hvEq, unResult, valNumber, Scalar.word, unMake]
            simp only [Scalar.size] at hx
            first
            | ( rw [← ha]
                exact Reaches.mov _ t env.operand)
            |
              exact
                Reaches.bin_to
                  (by
                    simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
                    first
                    | exact xor_mask (w := 64) (k := 64) (by omega) hx
                    | exact xor_mask (w := 64) (k := 8) (by omega) hx
                    | exact xor_mask (w := 64) (k := 32) (by omega) hx
                    | exact e₃ hx
                    | exact mask_ofNat (w := 64) env.x 8 (by omega))⟩

/-- A unary operation of its type gives a scalar of its result type, whose word its code computes
from the operand's word. -/
private theorem un_reaches {env : UnExecState width.bits} {op : Core.UnOp} {ty : Scalar}
    (ready : UnReachesReady (width := width) env op ty) :
    UnReachesGoal (width := width) env op ty := by
  rcases width with ⟨wb, valid⟩
  rcases valid with rfl | rfl
  · exact un_reaches_w32 ready
  · exact un_reaches_w64 ready

/-- A wide scalar on a valid target width implies the target is 32-bit and the scalar is 64-bit. -/
private theorem width_w32_of_wide {width : Width} {s : Scalar} (h : width.bytes < s.bytes width) :
    width = .w32 ∧ (s = .u64 ∨ s = .i64) := by
  have hw32 : width = .w32 := by
    rcases width.valid with hw | hw
    · cases width
      simp only at hw
      subst hw
      rfl
    · exfalso
      cases s <;> simp [Scalar.bytes, Width.bytes, hw] at h
  subst hw32
  have hs : s = .u64 ∨ s = .i64 := by cases s <;> simp [Scalar.bytes, Width.bytes, Width.w32] at h ⊢
  exact ⟨rfl, hs⟩

/-- Obligation proved by a pure 64-bit unary instruction pair writing into `(rlo, rhi)`. -/
private abbrev WideUnOut (ctx : Flat.Ctx 32) (a₀ a₁ : Alloc) (mc : Flat.Stmt) (rlo rhi n : Nat)
    (fst₁ : Flat.State 32) : Prop :=
  ∃ (fst' : Flat.State 32) (charged : Nat),
    a₀.nextSlot ≤ a₁.nextSlot ∧
      a₀.work + charged ≤ a₁.work ∧
      Reaches ctx mc fst₁ { fst' with cost := fst'.cost + charged } ∧
      (∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst₁.frame.slots k) ∧
      fst'.frame.dataAddr = fst₁.frame.dataAddr ∧
      fst'.mem = fst₁.mem ∧
      fst'.world = fst₁.world ∧
      fst'.cost = fst₁.cost ∧
      fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
      fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)

/-- Inputs for executing a pure two-word Flat branch into `(rlo, rhi)`. This is data. -/
private structure WidePairInput where
  /-- the 32-bit Flat execution context -/
  ctx : Flat.Ctx 32
  /-- allocator state before the pure builder -/
  a₀ : Alloc
  /-- allocator state after the pure builder -/
  a₁ : Alloc
  /-- statement returned by the builder -/
  mc : Flat.Stmt
  /-- pure branch statement expected from `pure branch` -/
  branch : Flat.Stmt
  /-- low result slot -/
  rlo : Nat
  /-- high result slot -/
  rhi : Nat
  /-- expected 64-bit numeric result -/
  val : Nat
  /-- starting 32-bit Flat state -/
  fst₁ : Flat.State 32
  /-- resulting 32-bit Flat frame -/
  fr' : Flat.Frame 32

/-- Proof obligations for executing a pure two-word Flat branch. This is proof-only evidence. -/
private structure WidePairReady (inp : WidePairInput) : Prop where
  /-- the builder returns `inp.branch` cleanly -/
  hmc : (pure inp.branch : M Flat.Stmt) inp.a₀ = .ok (inp.mc, inp.a₁)
  /-- executing `inp.branch` yields `inp.fr'` -/
  hexec : execPure inp.fst₁.frame inp.branch = some inp.fr'
  /-- `inp.branch` writes only `inp.rlo` and `inp.rhi` -/
  hwrites : ∀ k, k ≠ inp.rlo → k ≠ inp.rhi → k ∉ pureWrites inp.branch
  /-- low slot holds `inp.val % 2 ^ 32` -/
  hrlo : inp.fr'.slots inp.rlo = BitVec.ofNat 32 (inp.val % 2 ^ 32)
  /-- high slot holds `inp.val / 2 ^ 32` -/
  hrhi : inp.fr'.slots inp.rhi = BitVec.ofNat 32 (inp.val / 2 ^ 32)

/-- A pure Flat branch that writes only `rlo` and `rhi` satisfies `WideUnOut`. -/
private theorem widePair_pure_exec (inp : WidePairInput) (ready : WidePairReady inp) :
    WideUnOut inp.ctx inp.a₀ inp.a₁ inp.mc inp.rlo inp.rhi inp.val inp.fst₁ := by
  obtain ⟨hMc, hA⟩ := M.pure_ok.1 ready.hmc
  rw [← hMc, ← hA]
  exact
    ⟨{ inp.fst₁ with frame := inp.fr' }, 0, Nat.le_refl _, by omega,
      Reaches.of_execPure ready.hexec, fun k _ h1 h2 =>
      execPure_slots ready.hexec (ready.hwrites k h1 h2), execPure_dataAddr ready.hexec, rfl, rfl,
      rfl, ready.hrlo, ready.hrhi⟩

/-- Checked type of a unary operation matches `unResult op ty`. -/
private theorem un_sim_chkTy {low : Lowered} {chk : Checked} {op : Core.UnOp} {ty : Scalar}
    {arg : Atom} (before : Before run low chk (.un op ty arg) st fst) :
    chk.ty = some (.scalar (unResult op ty)) := by
  have hTyped := before.typed
  simp only [Check.typeOf] at hTyped
  obtain ⟨_, _, hAfterArg⟩ := valExBind_ok hTyped
  obtain ⟨t, typed, eqPure⟩ := valExBind_ok hAfterArg
  have eq : some t = chk.ty := Except.ok.inj eqPure
  cases op <;> cases ty <;> simp only [Check.unTy] at typed <;> (try split at typed) <;>
    simp only [Except.ok.injEq, reduceCtorEq] at typed <;>
    cases typed <;>
    simp only [unResult, ← eq]

/-- Shared inputs for simulating a 32-bit unary operation involving at least one 64-bit operand or
result. This is data. -/
private structure UnWideCtx where
  /-- the enclosing 32-bit function run -/
  run : Run .w32
  /-- the lowered expression -/
  low : Lowered
  /-- the checked expression -/
  chk : Checked
  /-- the Core unary operator -/
  op : Core.UnOp
  /-- the input scalar type -/
  ty : Scalar
  /-- the operand atom -/
  arg : Atom
  /-- the Core state before the operation -/
  st : State
  /-- the Flat state before the operation -/
  fst : Flat.State 32
  /-- the input scalar's natural value -/
  x : Nat
  /-- the Core result value -/
  val : Val

/-- Shared proof obligations for simulating a 32-bit unary operation involving a wide scalar. This
is proof-only evidence. -/
private structure UnWideReady (u : UnWideCtx) : Prop where
  /-- pre-state invariant for the unary operation -/
  before : Before u.run u.low u.chk (.un u.op u.ty u.arg) u.st u.fst
  /-- checked type equals `unResult u.op u.ty` -/
  chkTy : u.chk.ty = some (.scalar (unResult u.op u.ty))
  /-- operand atom evaluates to `.scalar u.ty u.x` -/
  vx : u.arg.eval .w32 u.st.cells = some (.scalar u.ty u.x)
  /-- `u.x` fits in `u.ty` -/
  lx : u.x < u.ty.size .w32
  /-- Core's unary operator yields `u.val` -/
  applied : u.op.apply .w32 u.ty u.x = some u.val

/-- Builder passed to `toDestWide` for a wide-to-wide unary operation. -/
private def unWwBuilder (op : Core.UnOp) (alo ahi : Flat.Operand) (rlo rhi : Nat) : M Flat.Stmt :=
  match op with
  | .not => pure (seqs [.bin rlo .bxor alo (.imm u32Mask), .bin rhi .bxor ahi (.imm u32Mask)])
  | _ => pure (seqs [.mov rlo alo, .mov rhi ahi])

/-- Target slots and allocator states for a pure 64-bit unary builder on a 32-bit target. This is
data. -/
private structure WideUnTarget where
  /-- the 32-bit Flat execution context -/
  ctx : Flat.Ctx 32
  /-- allocator state after evaluating the operand -/
  mid : Alloc
  /-- allocator state before the pure builder -/
  a₀ : Alloc
  /-- allocator state after the pure builder -/
  a₁ : Alloc
  /-- low destination slot -/
  rlo : Nat
  /-- high destination slot -/
  rhi : Nat
  /-- starting 32-bit Flat state -/
  fst₁ : Flat.State 32
  /-- statement returned by the builder -/
  mc : Flat.Stmt

/-- Evaluated 64-bit operand pair for pure wide-to-wide unary builders. This is proof-only
evidence. -/
private structure WideUnPairReady (mid : Alloc) (alo ahi : Flat.Operand) (x : Nat)
    (fst₁ : Flat.State 32) : Prop where
  /-- input fits in 64 bits -/
  xLt : x < 2 ^ 64
  /-- low operand holds `x % 2 ^ 32` -/
  lo : alo.eval fst₁.frame = BitVec.ofNat 32 (x % 2 ^ 32)
  /-- high operand holds `x / 2 ^ 32` -/
  hi : ahi.eval fst₁.frame = BitVec.ofNat 32 (x / 2 ^ 32)
  /-- high operand's slots lie below `mid.nextSlot` -/
  ahiBelow : ∀ m ∈ operandSlots ahi, m < mid.nextSlot

/-- Destination slot freshness and distinctness for pure 64-bit unary builders. This is proof-only
evidence. -/
private structure WideDestBounds (mid : Alloc) (rlo rhi : Nat) : Prop where
  /-- low destination slot is fresh relative to `mid` -/
  loGe : mid.nextSlot ≤ rlo
  /-- low and high destination slots are distinct -/
  ne : rlo ≠ rhi

/-- Moving a 64-bit operand pair `(alo, ahi)` into `(tgt.rlo, tgt.rhi)` satisfies `WideUnOut`. -/
private theorem un_ww_mov {tgt : WideUnTarget} {alo ahi : Flat.Operand} {x : Nat}
    (pair : WideUnPairReady tgt.mid alo ahi x tgt.fst₁)
    (bounds : WideDestBounds tgt.mid tgt.rlo tgt.rhi)
    (hmc :
      (pure (seqs [.mov tgt.rlo alo, .mov tgt.rhi ahi]) : M Flat.Stmt) tgt.a₀ =
        .ok (tgt.mc, tgt.a₁)) :
    WideUnOut tgt.ctx tgt.a₀ tgt.a₁ tgt.mc tgt.rlo tgt.rhi x tgt.fst₁ := by
  let branch := seqs [.mov tgt.rlo alo, .mov tgt.rhi ahi]
  let f1 := tgt.fst₁.frame.set tgt.rlo (alo.eval tgt.fst₁.frame)
  let f2 := f1.set tgt.rhi (ahi.eval f1)
  have hahi1 : ahi.eval f1 = BitVec.ofNat 32 (x / 2 ^ 32) := by
    rw [operand_eval_congr ahi (f₂ := tgt.fst₁.frame) fun m hm => by
        have := pair.ahiBelow m hm
        have := bounds.loGe
        simp [f1, Frame.set_slots, show m ≠ tgt.rlo by omega]]
    exact pair.hi
  exact
    widePair_pure_exec ⟨tgt.ctx, tgt.a₀, tgt.a₁, tgt.mc, branch, tgt.rlo, tgt.rhi, x, tgt.fst₁, f2⟩
      ⟨hmc, by simp only [execPure, seqs, Option.bind_some, Flat.Operand.eval, branch, f2, f1],
        fun k h1 h2 => by simp [branch, pureWrites, seqs, h1, h2], by
        dsimp only [f2, f1]
        simp only [Frame.set_slots, bounds.ne, ↓reduceIte]
        exact pair.lo, by simp only [f2, Frame.set_slots, ↓reduceIte, hahi1]⟩

/-- Bitwise complement of a 64-bit operand pair `(alo, ahi)` into `(tgt.rlo, tgt.rhi)` satisfies
`WideUnOut`. -/
private theorem un_ww_not {tgt : WideUnTarget} {alo ahi : Flat.Operand} {x : Nat}
    (pair : WideUnPairReady tgt.mid alo ahi x tgt.fst₁)
    (bounds : WideDestBounds tgt.mid tgt.rlo tgt.rhi)
    (hmc :
      (pure (seqs [.bin tgt.rlo .bxor alo (.imm u32Mask), .bin tgt.rhi .bxor ahi (.imm u32Mask)]) :
            M Flat.Stmt)
          tgt.a₀ =
        .ok (tgt.mc, tgt.a₁)) :
    WideUnOut tgt.ctx tgt.a₀ tgt.a₁ tgt.mc tgt.rlo tgt.rhi (2 ^ 64 - 1 - x) tgt.fst₁ := by
  have lx64 := pair.xLt
  let branch := seqs [.bin tgt.rlo .bxor alo (.imm u32Mask), .bin tgt.rhi .bxor ahi (.imm u32Mask)]
  let f1 :=
    tgt.fst₁.frame.set tgt.rlo
      (Flat.BinOp.bxor.eval (alo.eval tgt.fst₁.frame) (BitVec.ofNat 32 u32Mask))
  let f2 := f1.set tgt.rhi (Flat.BinOp.bxor.eval (ahi.eval f1) (BitVec.ofNat 32 u32Mask))
  have h1 :
    BitVec.ofNat 32 (x % 2 ^ 32) ^^^ BitVec.ofNat 32 u32Mask =
      BitVec.ofNat 32 ((2 ^ 64 - 1 - x) % 2 ^ 32) := by
    rw [show (u32Mask : Nat) = 2 ^ 32 - 1 from rfl,
      xor_mask (w := 32) (k := 32) (by omega) (Nat.mod_lt _ (by decide))]
    congr 1
    omega
  have h2 :
    BitVec.ofNat 32 (x / 2 ^ 32) ^^^ BitVec.ofNat 32 u32Mask =
      BitVec.ofNat 32 ((2 ^ 64 - 1 - x) / 2 ^ 32) := by
    rw [show (u32Mask : Nat) = 2 ^ 32 - 1 from rfl,
      xor_mask (w := 32) (k := 32) (by omega) (by omega)]
    congr 1
    omega
  have hahi1 : ahi.eval f1 = BitVec.ofNat 32 (x / 2 ^ 32) := by
    rw [operand_eval_congr ahi (f₂ := tgt.fst₁.frame) fun m hm => by
        have := pair.ahiBelow m hm
        have := bounds.loGe
        simp [f1, Frame.set_slots, show m ≠ tgt.rlo by omega]]
    exact pair.hi
  exact
    widePair_pure_exec
      ⟨tgt.ctx, tgt.a₀, tgt.a₁, tgt.mc, branch, tgt.rlo, tgt.rhi, 2 ^ 64 - 1 - x, tgt.fst₁, f2⟩
      ⟨hmc, by simp only [execPure, seqs, Option.bind_some, Flat.Operand.eval, branch, f2, f1],
        fun k h1' h2' => by simp [branch, pureWrites, seqs, h1', h2'], by
        dsimp only [f2, f1]
        simp only [Frame.set_slots, bounds.ne, ↓reduceIte, Flat.BinOp.eval, pair.lo]
        exact h1, by
        dsimp only [f2]
        simp only [Frame.set_slots, ↓reduceIte, Flat.BinOp.eval, hahi1]
        exact h2⟩

/-- Named outcome of per-operator wide unary case analysis. This is proof-only evidence. -/
private structure WideUnCaseOut (u : UnWideCtx) (mid : Alloc) (builder : Nat → Nat → M Flat.Stmt)
    (fst₁ : Flat.State 32) (n : Nat) : Prop where
  /-- Core result equals `.scalar (unResult u.op u.ty) n` -/
  valEq : u.val = .scalar (unResult u.op u.ty) n
  /-- `n` fits in `unResult u.op u.ty` -/
  nLt : n < (unResult u.op u.ty).size .w32
  /-- the builder satisfies `WideUnOut` for any fresh `(rlo, rhi)` -/
  makes :
    ∀ rlo rhi (a₀ a₁ : Alloc) mc,
      mid.nextSlot ≤ rlo →
        mid.nextSlot ≤ rhi →
        rlo < a₀.nextSlot →
        rhi < a₀.nextSlot →
        rlo ≠ rhi → builder rlo rhi a₀ = .ok (mc, a₁) → WideUnOut u.run.flat a₀ a₁ mc rlo rhi n fst₁

/-- Evaluated 64-bit operand pair for a wide-to-wide unary operation. This is proof-only
evidence. -/
private structure WwOperandReady (u : UnWideCtx) (mid : Alloc) (alo ahi : Flat.Operand)
    (fst₁ : Flat.State 32) : Prop where
  /-- input scalar is 64-bit -/
  ty64 : u.ty = .u64 ∨ u.ty = .i64
  /-- result scalar is 64-bit -/
  out64 : unResult u.op u.ty = .u64 ∨ unResult u.op u.ty = .i64
  /-- low operand holds `u.x % 2 ^ 32` -/
  halo : alo.eval fst₁.frame = BitVec.ofNat 32 (u.x % 2 ^ 32)
  /-- high operand holds `u.x / 2 ^ 32` -/
  hahi : ahi.eval fst₁.frame = BitVec.ofNat 32 (u.x / 2 ^ 32)
  /-- high operand's slots lie below `mid.nextSlot` -/
  ahiB : ∀ m ∈ operandSlots ahi, m < mid.nextSlot

/-- Wrapping 64-bit-to-64-bit conversion preserves the numeric value `u.x`. -/
private theorem un_ww_convW_val {u : UnWideCtx} {target : Scalar} (ready : UnWideReady u)
    (hty64 : u.ty = .u64 ∨ u.ty = .i64) (hout64 : target = .u64 ∨ target = .i64)
    (hOp : u.op = .convW target) : u.val = .scalar target u.x ∧ u.x < target.size .w32 := by
  have lx64 : u.x < 2 ^ 64 := by
    have lx := ready.lx
    rcases hty64 with h | h <;> simpa [h, Scalar.size] using lx
  have applied := ready.applied
  rw [hOp] at applied
  rcases hty64 with h | h <;> rcases hout64 with ht | ht <;>
    ( rw [h] at applied
      rw [ht] at applied ⊢
      simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, ↓reduceIte, Scalar.toInt,
        Scalar.size, Scalar.ofInt, Scalar.signed, Option.some.injEq] at applied
      refine ⟨?_, lx64⟩
      rw [← applied]
      congr 1
      (try split) <;> omega)

/-- Non-wrapping 64-bit-to-64-bit conversion preserves the numeric value `u.x`. -/
private theorem un_ww_conv_val {u : UnWideCtx} {target : Scalar} (ready : UnWideReady u)
    (hty64 : u.ty = .u64 ∨ u.ty = .i64) (hout64 : target = .u64 ∨ target = .i64)
    (hOp : u.op = .conv target) : u.val = .scalar target u.x ∧ u.x < target.size .w32 := by
  have applied := ready.applied
  rw [hOp] at applied
  obtain ⟨y, cw⟩ := conv_word_out applied ready.lx
  have hyx : y = u.x := by
    have wy := cw.wordEq
    rcases hty64 with h | h <;> rcases hout64 with ht | ht <;>
      ( rw [h, ht] at wy
        simpa [Scalar.word] using wy)
  subst hyx
  exact ⟨cw.valEq, cw.lt⟩

/-- Bitwise-not on a 64-bit scalar produces `2 ^ 64 - 1 - u.x`. -/
private theorem un_ww_not_val {u : UnWideCtx} (ready : UnWideReady u)
    (hty64 : u.ty = .u64 ∨ u.ty = .i64) (hOp : u.op = .not) :
    u.val = .scalar (unResult u.op u.ty) (2 ^ 64 - 1 - u.x) ∧
      2 ^ 64 - 1 - u.x < (unResult u.op u.ty).size .w32 := by
  have lx := ready.lx
  have applied := ready.applied
  rw [hOp] at applied
  rcases hty64 with h | h <;>
    ( rw [h] at applied lx
      simp only [Core.UnOp.apply, Option.some.injEq] at applied
      simp only [hOp, h, unResult, Scalar.size] at lx ⊢
      exact ⟨applied.symm, by omega⟩)

/-- Case analysis for wide-to-wide unary operations on 32-bit targets. -/
private theorem un_ww_opCase {u : UnWideCtx} {mid : Alloc} {alo ahi : Flat.Operand}
    {fst₁ : Flat.State 32} (ready : UnWideReady u) (ops : WwOperandReady u mid alo ahi fst₁) :
    ∃ n, WideUnCaseOut u mid (unWwBuilder u.op alo ahi) fst₁ n := by
  have lx64 : u.x < 2 ^ 64 := by
    have lx := ready.lx
    rcases ops.ty64 with h | h <;> simpa [h, Scalar.size] using lx
  have applied := ready.applied
  have hout64 := ops.out64
  have hPair : WideUnPairReady mid alo ahi u.x fst₁ := ⟨lx64, ops.halo, ops.hahi, ops.ahiB⟩
  cases hOp : u.op with
  | not =>
    have hv := un_ww_not_val ready ops.ty64 hOp
    exact
      ⟨2 ^ 64 - 1 - u.x, hv.1, hv.2, fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc =>
        un_ww_not (tgt := ⟨u.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) hPair ⟨hrlo_ge, hrNe⟩
          (by simpa [unWwBuilder] using hmc)⟩
  | toU64 =>
    rw [hOp] at applied
    rcases ops.ty64 with h | h <;>
      ( rw [h] at applied
        simp only [Core.UnOp.apply, Option.some.injEq] at applied)
    all_goals
      exact
        ⟨u.x, by
          rw [hOp, unResult]
          exact applied.symm, by
          simp [hOp, unResult, Scalar.size]
          omega, fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc =>
          un_ww_mov (tgt := ⟨u.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) hPair ⟨hrlo_ge, hrNe⟩
            (by simpa [unWwBuilder] using hmc)⟩
  | conv target =>
    rw [hOp] at hout64
    simp only [unResult] at hout64
    have h_eq := un_ww_conv_val ready ops.ty64 hout64 hOp
    exact
      ⟨u.x, by
        rw [hOp, unResult]
        exact h_eq.1, by
        rw [hOp, unResult]
        exact h_eq.2, fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc =>
        un_ww_mov (tgt := ⟨u.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) hPair ⟨hrlo_ge, hrNe⟩
          (by simpa [unWwBuilder] using hmc)⟩
  | convW target =>
    rw [hOp] at hout64
    simp only [unResult] at hout64
    have h_eq := un_ww_convW_val ready ops.ty64 hout64 hOp
    exact
      ⟨u.x, by
        rw [hOp, unResult]
        exact h_eq.1, by
        rw [hOp, unResult]
        exact h_eq.2, fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc =>
        un_ww_mov (tgt := ⟨u.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) hPair ⟨hrlo_ge, hrNe⟩
          (by simpa [unWwBuilder] using hmc)⟩
  | toU8
  | toU8W
  | toUsize =>
    exfalso
    rw [hOp] at hout64
    rcases hout64 with h | h <;> simp [unResult] at h

/-- A wide-to-wide unary operation on a 32-bit target simulates. -/
private theorem un_sim_ww (u : UnWideCtx) (ready : UnWideReady u)
    (hIn : Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32) :
    ∃ fuel,
      Finish u.run u.low.scope u.low.before u.chk.ty u.low.dest u.fst (.value u.val u.st.tick)
        (Flat.exec u.run.flat fuel u.low.code u.fst) := by
  have hty64 := (width_w32_of_wide hIn).2
  have hout64 := (width_w32_of_wide hOut).2
  have hInS : u.low.scope.width.bytes < u.ty.bytes u.low.scope.width := by
    simpa only [ready.before.inv.scopeWidth] using hIn
  have hOutS : u.low.scope.width.bytes < (unResult u.op u.ty).bytes u.low.scope.width := by
    simpa only [ready.before.inv.scopeWidth] using hOut
  have hlow := ready.before.lowered
  simp only [lowerExp_un, Millipede.Lower.lowerUn, hInS, ↓reduceIte] at hlow
  obtain ⟨wideRes, mid, hWideStep⟩ := valBind_ok hlow
  have hRestOk :
    (do
          let c₂ ←
            toDestWide u.low.scope.width (.scalar (unResult u.op u.ty)) u.low.dest
                (unWwBuilder u.op wideRes.2.1 wideRes.2.2)
          pure (seqs [.tick 1, wideRes.1, c₂]))
        mid =
      .ok (u.low.code, u.low.after) := by
    have rest := hWideStep.2
    cases hOp : u.op <;> simp only [hOp, unResult] at hOutS rest <;>
      simp only [hOutS, ↓reduceIte] at rest <;>
      exact rest
  obtain ⟨c₂, m₂, h2Step⟩ := valBind_ok hRestOk
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨fst₁, wAtom⟩ :=
    atomWide_word_out (req :=
      ⟨u.run, u.low.scope, u.low.before, mid, u.st.tick, { u.fst with cost := u.fst.cost + 1 },
        u.arg, u.ty, u.x⟩)
      ready.before.inv.tick hWideStep.1 ready.vx hIn
  have gBuilder : ∀ rlo rhi, Grows (unWwBuilder u.op wideRes.2.1 wideRes.2.2 rlo rhi) := fun _ _ =>
    by cases u.op <;> exact grows_pure _
  rw [← lowCode]
  refine
    ready.before.storesCharged ready.chkTy wAtom.fresh
      ⟨valGrows_atomWide hWideStep.1,
        grows_toDestWide u.low.scope.width (.scalar (unResult u.op u.ty)) u.low.dest
          (unWwBuilder u.op wideRes.2.1 wideRes.2.2) gBuilder mid c₂ u.low.after h2Step.1⟩
      (by simp) fun sReady => ?_
  have h2W :
    toDestWide .w32 (.scalar (unResult u.op u.ty)) u.low.dest
        (unWwBuilder u.op wideRes.2.1 wideRes.2.2) mid =
      .ok (c₂, u.low.after) := by
    simpa only [ready.before.inv.scopeWidth] using h2Step.1
  have hahiB : ∀ m ∈ operandSlots wideRes.2.2, m < mid.nextSlot := fun m hm =>
    atomWide_below ready.before.inv.tick ready.vx hWideStep.1 m (by simp [hm])
  obtain ⟨n, hCase⟩ :=
    un_ww_opCase (alo := wideRes.2.1) (fst₁ := fst₁) ready
      ⟨hty64, hout64, by simpa [Width.w32] using wAtom.lo, by simpa [Width.w32] using wAtom.hi,
        hahiB⟩
  rw [hCase.valEq]
  obtain ⟨fst₂, charged, hToDest⟩ :=
    toDestWide_stored sReady hOut (by simp [Ty.admits, hCase.nLt]) hCase.makes h2W
  obtain ⟨wle, reach₂, stored⟩ := hToDest
  exact ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) wle, wAtom.reach.seq reach₂, stored⟩

/-- Builder passed to `toDest` for a wide-to-narrow unary operation on a 32-bit target. -/
private def unWnMake (op : Core.UnOp) (alo : Flat.Operand) (t : Nat) : Flat.Stmt :=
  match op with
  | .toU8W => .bin t .band alo (.imm 255)
  | .convW target =>
    if target.bytes .w32 < 4 then
      if target.signed then .seq (.mov t alo) (canonOf .w32 target t)
      else .bin t .band alo (.imm (target.size .w32 - 1))
    else .mov t alo
  | _ => .mov t alo

/-- Executing `.mov t alo` sets slot `t` to `b` when `alo` evaluates to `b`. -/
private theorem reaches_mov_of {ctx : Flat.Ctx 32} {fst₁ : Flat.State 32} {t : Nat}
    {alo : Flat.Operand} {b : Word 32} (h : alo.eval fst₁.frame = b) :
    Reaches ctx (.mov t alo) fst₁ { fst₁ with frame := fst₁.frame.set t b } := by
  rw [← h]
  exact Reaches.mov _ t alo

/-- Bitwise masking a 32-bit low word with `255` produces `x % 256`. -/
private theorem mask_lo_255 {alo : Flat.Operand} {fst₁ : Flat.State 32} {x : Nat}
    (halo : alo.eval fst₁.frame = BitVec.ofNat 32 (x % 2 ^ 32)) :
    Flat.BinOp.band.eval (alo.eval fst₁.frame) (BitVec.ofNat 32 255) =
      BitVec.ofNat 32 (x % 256) := by
  simp only [Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  erw [BitVec.toNat_and, halo, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt (by decide : 255 < 2 ^ 32),
    Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x (by decide : 0 < 256)) (by decide : 256 < 2 ^ 32))]
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd x (by decide : 256 ∣ 2 ^ 32)]

/-- Goal proved by the per-operator helpers of `un_sim_wn`. -/
private def UnWnCaseGoal (u : UnWideCtx) (alo : Flat.Operand) (fst₁ : Flat.State 32) : Prop :=
  ∃ n,
    u.val = .scalar (unResult u.op u.ty) n ∧
      n < (unResult u.op u.ty).size .w32 ∧
      ∀ t,
        Reaches u.run.flat (unWnMake u.op alo t) fst₁
          { fst₁ with
            frame := fst₁.frame.set t (BitVec.ofNat 32 ((unResult u.op u.ty).word .w32 n)) }

/-- Evaluated low word of a 64-bit operand for wide-to-narrow unary operations. This is proof-only
evidence. -/
private structure WnOperandReady (u : UnWideCtx) (alo : Flat.Operand) (fst₁ : Flat.State 32) :
    Prop where
  /-- input scalar is 64-bit -/
  ty64 : u.ty = .u64 ∨ u.ty = .i64
  /-- result scalar is not 64-bit -/
  outNarrow : unResult u.op u.ty ≠ .u64 ∧ unResult u.op u.ty ≠ .i64
  /-- low operand holds `u.x % 2 ^ 32` -/
  halo : alo.eval fst₁.frame = BitVec.ofNat 32 (u.x % 2 ^ 32)

/-- Evaluated operand context for wide-to-narrow unary case analysis. This is data. -/
private structure WnEvalCtx where
  /-- wide unary operation context -/
  ctx : UnWideCtx
  /-- lowered low-word operand -/
  alo : Flat.Operand
  /-- 32-bit Flat state after operand evaluation -/
  fst₁ : Flat.State 32

/-- Wide-to-narrow `.conv` case on 32-bit targets satisfies `UnWnCaseGoal`. -/
private theorem un_wn_conv {ec : WnEvalCtx} {target : Scalar} (ready : UnWideReady ec.ctx)
    (ops : WnOperandReady ec.ctx ec.alo ec.fst₁) (hOp : ec.ctx.op = .conv target) :
    UnWnCaseGoal ec.ctx ec.alo ec.fst₁ := by
  have lx64 : ec.ctx.x < 2 ^ 64 := by
    have lx := ready.lx
    rcases ops.ty64 with h | h <;> simpa [h, Scalar.size] using lx
  have htarget_ne : target ≠ .u64 ∧ target ≠ .i64 := by
    have ho := ops.outNarrow
    rw [hOp, unResult] at ho
    exact ho
  have applied := ready.applied
  rw [hOp] at applied
  cases target with
  | u64
  | i64 =>
    exfalso
    first
    | exact htarget_ne.1 rfl
    | exact htarget_ne.2 rfl
  | u8
  | u32
  | usize
  | i32
  | bool =>
    rcases ops.ty64 with h | h <;>
      ( rw [h] at applied
        simp only [Core.UnOp.apply, Scalar.fits, Scalar.toInt, Scalar.size, Scalar.minInt,
          Scalar.maxInt, Scalar.ofInt, Scalar.signed, bne_iff_ne, Bool.and_eq_true,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at applied
        (try split at applied) <;> (try split at applied) <;>
          (try simp only [reduceCtorEq] at applied))
    all_goals
      have hvEq : ec.ctx.val = _ := (Option.some.inj applied).symm
      refine
        ⟨_, by
          rw [hOp, unResult]
          exact hvEq, by
          simp [hOp, unResult, Scalar.size, Width.w32]
          omega, fun t => ?_⟩
      simp only [hOp, unWnMake, unResult, word_w32_eq]
      refine reaches_mov_of ?_
      erw [ops.halo]
      congr 1
      try simp only [← Int.ofNat_emod, Int.toNat_natCast]
      try ((try split) <;> omega)

/-- Wide-to-narrow `.convW .u8` case on 32-bit targets satisfies `UnWnCaseGoal`. -/
private theorem un_wn_convW_u8 {ec : WnEvalCtx} (ready : UnWideReady ec.ctx)
    (ops : WnOperandReady ec.ctx ec.alo ec.fst₁) (hOp : ec.ctx.op = .convW .u8) :
    UnWnCaseGoal ec.ctx ec.alo ec.fst₁ := by
  have lx64 : ec.ctx.x < 2 ^ 64 := by
    have lx := ready.lx
    rcases ops.ty64 with h | h <;> simpa [h, Scalar.size] using lx
  have applied := ready.applied
  rw [hOp] at applied
  rcases ops.ty64 with h | h <;>
    ( rw [h] at applied
      simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, ↓reduceIte, Scalar.toInt,
        Scalar.size, Scalar.ofInt, Scalar.signed, Option.some.injEq] at applied)
  · refine
      ⟨_, by
        rw [hOp, unResult]
        exact applied.symm, by
        simp [hOp, unResult, Scalar.size]
        omega, fun t => ?_⟩
    simp only [hOp, unWnMake, unResult, word_w32_eq, Scalar.bytes, Scalar.size, Scalar.signed]
    refine Reaches.bin_to ?_
    simp only [Operand.eval_imm]
    erw [mask_lo_255 ops.halo]
    congr 1
  · refine
      ⟨_, by
        rw [hOp, unResult]
        exact applied.symm, by
        simp [hOp, unResult, Scalar.size]
        omega, fun t => ?_⟩
    simp only [hOp, unWnMake, unResult, word_w32_eq, Scalar.bytes, Scalar.size, Scalar.signed]
    refine Reaches.bin_to ?_
    simp only [Operand.eval_imm]
    erw [mask_lo_255 ops.halo]
    congr 1
    simp only [Bool.true_and]
    split <;> omega

/-- Wide-to-narrow `.convW` case on 32-bit targets satisfies `UnWnCaseGoal`. -/
private theorem un_wn_convW {ec : WnEvalCtx} {target : Scalar} (ready : UnWideReady ec.ctx)
    (ops : WnOperandReady ec.ctx ec.alo ec.fst₁) (hOp : ec.ctx.op = .convW target) :
    UnWnCaseGoal ec.ctx ec.alo ec.fst₁ := by
  have lx64 : ec.ctx.x < 2 ^ 64 := by
    have lx := ready.lx
    rcases ops.ty64 with h | h <;> simpa [h, Scalar.size] using lx
  have htarget_ne : target ≠ .u64 ∧ target ≠ .i64 := by
    have ho := ops.outNarrow
    rw [hOp, unResult] at ho
    exact ho
  have applied := ready.applied
  rw [hOp] at applied
  cases target with
  | u64
  | i64 =>
    exfalso
    first
    | exact htarget_ne.1 rfl
    | exact htarget_ne.2 rfl
  | bool
  | usize => simp [Core.UnOp.apply, Scalar.hasWrap] at applied
  | u8 => exact un_wn_convW_u8 ready ops hOp
  | u32
  | i32 =>
    rcases ops.ty64 with h | h <;>
      ( rw [h] at applied
        simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, ↓reduceIte, Scalar.toInt,
          Scalar.size, Scalar.ofInt, Scalar.signed, Option.some.injEq] at applied)
    all_goals
      refine
        ⟨_, by
          rw [hOp, unResult]
          exact applied.symm, by
          simp [hOp, unResult, Scalar.size]
          first
          | ( apply Nat.mod_lt
              decide)
          | exact Int.toNat_lt (by omega)
          | omega,
          fun t => ?_⟩
      simp only [hOp, unWnMake, unResult, Scalar.bytes, show ¬4 < 4 by decide, ↓reduceIte,
        word_w32_eq]
      refine reaches_mov_of ?_
      erw [ops.halo]
      congr 1
      try simp only [← Int.ofNat_emod, Int.toNat_natCast]
      try ((try split) <;> omega)

/-- Wide-to-narrow `.toU8` case on 32-bit targets satisfies `UnWnCaseGoal`. -/
private theorem un_wn_toU8 {u : UnWideCtx} {alo : Flat.Operand} {fst₁ : Flat.State 32}
    (ready : UnWideReady u) (ops : WnOperandReady u alo fst₁) (hOp : u.op = .toU8) :
    UnWnCaseGoal u alo fst₁ := by
  have applied := ready.applied
  rw [hOp] at applied
  have halo := ops.halo
  rcases ops.ty64 with h | h <;>
    ( rw [h] at applied
      simp only [Core.UnOp.apply] at applied
      split at applied <;> (try cases applied))
  all_goals
    rename_i hfit
    have hlt : u.x < 256 := by omega
    have hvEq : u.val = _ := (Option.some.inj applied).symm
    refine
      ⟨u.x, by
        rw [hOp, unResult]
        exact hvEq, by
        rw [hOp, unResult]
        exact hlt, fun t => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : u.x < 2 ^ 32)] at halo
    simp only [hOp, unWnMake, unResult, word_w32_eq]
    exact reaches_mov_of halo

/-- Wide-to-narrow `.toUsize` case on 32-bit targets satisfies `UnWnCaseGoal`. -/
private theorem un_wn_toUsize {u : UnWideCtx} {alo : Flat.Operand} {fst₁ : Flat.State 32}
    (ready : UnWideReady u) (ops : WnOperandReady u alo fst₁) (hOp : u.op = .toUsize) :
    UnWnCaseGoal u alo fst₁ := by
  have applied := ready.applied
  rw [hOp] at applied
  have halo := ops.halo
  rcases ops.ty64 with h | h <;>
    ( rw [h] at applied
      simp only [Core.UnOp.apply] at applied
      split at applied <;> (try cases applied))
  all_goals
    rename_i hfit
    have hvEq : u.val = _ := (Option.some.inj applied).symm
    have hlt' : u.x < 2 ^ 32 := by
      simp [Width.max, Width.w32] at hfit
      omega
    refine
      ⟨u.x, by
        rw [hOp, unResult]
        exact hvEq, by simpa [hOp, unResult, Scalar.size, Width.w32] using hlt', fun t => ?_⟩
    rw [Nat.mod_eq_of_lt hlt'] at halo
    simp only [hOp, unWnMake, unResult, word_w32_eq]
    exact reaches_mov_of halo

/-- Case analysis for wide-to-narrow unary operations on 32-bit targets. -/
private theorem un_wn_opCase {u : UnWideCtx} {alo : Flat.Operand} {fst₁ : Flat.State 32}
    (ready : UnWideReady u) (ops : WnOperandReady u alo fst₁) : UnWnCaseGoal u alo fst₁ := by
  have applied := ready.applied
  have hout_ne := ops.outNarrow
  cases hOp : u.op with
  | conv target => exact un_wn_conv (ec := ⟨u, alo, fst₁⟩) ready ops hOp
  | convW target => exact un_wn_convW (ec := ⟨u, alo, fst₁⟩) ready ops hOp
  | toU8 => exact un_wn_toU8 ready ops hOp
  | toUsize => exact un_wn_toUsize ready ops hOp
  | toU8W =>
    rw [hOp] at applied
    rcases ops.ty64 with h | h <;>
      ( rw [h] at applied
        simp only [Core.UnOp.apply, Option.some.injEq] at applied)
    all_goals
      refine
        ⟨u.x % 256, by
          rw [hOp, unResult]
          exact applied.symm, by
          rw [hOp, unResult]
          exact Nat.mod_lt _ (by decide), fun t => ?_⟩
      simp only [hOp, unWnMake, unResult, word_w32_eq]
      refine Reaches.bin_to ?_
      simp only [Operand.eval_imm]
      exact mask_lo_255 ops.halo
  | not =>
    exfalso
    rw [hOp] at hout_ne
    rcases ops.ty64 with h | h <;> simp [h, unResult] at hout_ne
  | toU64 =>
    exfalso
    rw [hOp] at hout_ne
    exact hout_ne.1 rfl

/-- A wide-to-narrow unary operation on a 32-bit target simulates. -/
private theorem un_sim_wn (u : UnWideCtx) (ready : UnWideReady u)
    (hIn : Width.w32.bytes < u.ty.bytes .w32)
    (hOut : ¬Width.w32.bytes < (unResult u.op u.ty).bytes .w32) :
    ∃ fuel,
      Finish u.run u.low.scope u.low.before u.chk.ty u.low.dest u.fst (.value u.val u.st.tick)
        (Flat.exec u.run.flat fuel u.low.code u.fst) := by
  have hty64 := (width_w32_of_wide hIn).2
  have houtSmall : (unResult u.op u.ty).bytes .w32 ≤ 4 := Nat.le_of_not_lt hOut
  have hout_ne : unResult u.op u.ty ≠ .u64 ∧ unResult u.op u.ty ≠ .i64 :=
    ⟨fun eq => by
      rw [eq] at houtSmall
      revert houtSmall
      decide, fun eq => by
      rw [eq] at houtSmall
      revert houtSmall
      decide⟩
  have hlow := ready.before.lowered
  rw [lowerExp_un] at hlow
  delta Millipede.Lower.lowerUn at hlow
  have hInS : u.low.scope.width.bytes < u.ty.bytes u.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hIn
  dsimp only at hlow
  simp only [hInS, ↓reduceIte] at hlow
  obtain ⟨wideRes, mid, hWideStep⟩ := valBind_ok hlow
  have rest := hWideStep.2
  have hRestOk :
    (do
          let c₂ ← toDest .w32 (.scalar (unResult u.op u.ty)) u.low.dest (unWnMake u.op wideRes.2.1)
          pure (seqs [.tick 1, wideRes.1, c₂]))
        mid =
      .ok (u.low.code, u.low.after) := by
    have hScopeW := ready.before.inv.scopeWidth
    cases hOp : u.op <;> simp only [hOp, unResult] at hOut rest <;> rw [hScopeW] at rest <;>
      simp only [hOut, ↓reduceIte] at rest <;>
      exact rest
  obtain ⟨c₂, m₂, h2Step⟩ := valBind_ok hRestOk
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨fst₁, wAtom⟩ :=
    atomWide_word_out (req :=
      ⟨u.run, u.low.scope, u.low.before, mid, u.st.tick, { u.fst with cost := u.fst.cost + 1 },
        u.arg, u.ty, u.x⟩)
      ready.before.inv.tick hWideStep.1 ready.vx hIn
  rw [← lowCode]
  refine
    ready.before.stores ready.chkTy wAtom.fresh
      ⟨valGrows_atomWide hWideStep.1,
        grows_toDest .w32 (.scalar (unResult u.op u.ty)) u.low.dest (unWnMake u.op wideRes.2.1) _ _
          _ h2Step.1⟩
      (by simp) fun sReady => ?_
  obtain ⟨n, hCase⟩ :=
    un_wn_opCase (alo := wideRes.2.1) (fst₁ := fst₁) ready
      ⟨hty64, hout_ne, by simpa [Width.w32] using wAtom.lo⟩
  obtain ⟨hValEq, hnLt, hmakes⟩ := hCase
  rw [hValEq]
  obtain ⟨fst₂, reach₂, stored⟩ :=
    toDest_stored sReady (word := (unResult u.op u.ty).word .w32 n) (v :=
      .scalar (unResult u.op u.ty) n) (by simp [Ty.admits, hnLt])
      (by simp [wordOf, Nat.le_of_not_lt hOut]) hmakes h2Step.1
  exact ⟨fst₂, wAtom.reach.seq reach₂, stored⟩

/-- Builder passed to `toDestWide` for a narrow-to-wide unary operation on a 32-bit target. -/
private def unNwBuilder (op : Core.UnOp) (ty : Scalar) (a : Flat.Operand) (rlo rhi : Nat) :
    M Flat.Stmt :=
  match op with
  | .toU64 => pure (seqs [.mov rlo a, .mov rhi (.imm 0)])
  | _ =>
    if ty == .i32 then pure (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)])
    else pure (seqs [.mov rlo a, .mov rhi (.imm 0)])

/-- Proof obligations for zero-extending a 32-bit operand `a` into a 64-bit value `n`. This is
proof-only evidence. -/
private structure ZeroExtReady (a : Flat.Operand) (n : Nat) (fst₁ : Flat.State 32) : Prop where
  /-- value fits in 32 bits -/
  nLt : n < 2 ^ 32
  /-- operand holds `n` as a 32-bit word -/
  word : a.eval fst₁.frame = BitVec.ofNat 32 n

/-- Zero-extending a 32-bit operand `a` into `(tgt.rlo, tgt.rhi)` satisfies `WideUnOut`. -/
private theorem un_nw_zero {tgt : WideUnTarget} {a : Flat.Operand} {n : Nat}
    (inp : ZeroExtReady a n tgt.fst₁) (hrNe : tgt.rlo ≠ tgt.rhi)
    (hmc :
      (pure (seqs [.mov tgt.rlo a, .mov tgt.rhi (.imm 0)]) : M Flat.Stmt) tgt.a₀ =
        .ok (tgt.mc, tgt.a₁)) :
    WideUnOut tgt.ctx tgt.a₀ tgt.a₁ tgt.mc tgt.rlo tgt.rhi n tgt.fst₁ := by
  let branch := seqs [.mov tgt.rlo a, .mov tgt.rhi (.imm 0)]
  let f1 := tgt.fst₁.frame.set tgt.rlo (a.eval tgt.fst₁.frame)
  let f2 := f1.set tgt.rhi 0#32
  exact
    widePair_pure_exec ⟨tgt.ctx, tgt.a₀, tgt.a₁, tgt.mc, branch, tgt.rlo, tgt.rhi, n, tgt.fst₁, f2⟩
      ⟨hmc, by simp only [execPure, seqs, Option.bind_some, Flat.Operand.eval, branch, f2, f1],
        fun k h1' h2' => by simp [branch, pureWrites, seqs, h1', h2'], by
        simp only [f2, f1, Frame.set_slots, hrNe, ↓reduceIte, Nat.mod_eq_of_lt inp.nLt]
        exact inp.word, by
        dsimp only [f2, Flat.Frame.set]
        simp only [↓reduceIte, Nat.div_eq_of_lt inp.nLt]⟩

/-- Proof obligations for sign-extending a 32-bit operand `a` into a 64-bit value `n`. This is
proof-only evidence. -/
private structure SignExtReady (mid : Alloc) (a : Flat.Operand) (x n : Nat) (fst₁ : Flat.State 32) :
    Prop where
  /-- input fits in 32 bits -/
  xLt : x < 2 ^ 32
  /-- `n` equals the 64-bit sign extension of `x` -/
  signedEq : x < 2 ^ 31 ∧ n = x ∨ 2 ^ 31 ≤ x ∧ n = 2 ^ 64 - 2 ^ 32 + x
  /-- operand holds `x` as a 32-bit word -/
  word : a.eval fst₁.frame = BitVec.ofNat 32 x
  /-- operand's slots lie below `mid.nextSlot` -/
  below : ∀ m ∈ operandSlots a, m < mid.nextSlot

/-- Sign-extending a 32-bit operand `a` into `(tgt.rlo, tgt.rhi)` via `sar 31` satisfies
`WideUnOut`. -/
private theorem un_nw_sign {tgt : WideUnTarget} {a : Flat.Operand} {x n : Nat}
    (inp : SignExtReady tgt.mid a x n tgt.fst₁) (bounds : WideDestBounds tgt.mid tgt.rlo tgt.rhi)
    (hmc :
      (pure (seqs [.mov tgt.rlo a, .bin tgt.rhi .sar a (.imm 31)]) : M Flat.Stmt) tgt.a₀ =
        .ok (tgt.mc, tgt.a₁)) :
    WideUnOut tgt.ctx tgt.a₀ tgt.a₁ tgt.mc tgt.rlo tgt.rhi n tgt.fst₁ := by
  let branch := seqs [.mov tgt.rlo a, .bin tgt.rhi .sar a (.imm 31)]
  let f1 := tgt.fst₁.frame.set tgt.rlo (a.eval tgt.fst₁.frame)
  let f2 := f1.set tgt.rhi (Flat.BinOp.sar.eval (a.eval f1) 31#32)
  have ha1 : a.eval f1 = BitVec.ofNat 32 x := by
    rw [operand_eval_congr a (f₂ := tgt.fst₁.frame) fun m hm => by
        have hk := inp.below m hm
        have := bounds.loGe
        simp [f1, Frame.set_slots, show m ≠ tgt.rlo by omega]]
    exact inp.word
  have hsar : BitVec.sshiftRight (BitVec.ofNat 32 x) 31 = BitVec.ofNat 32 (n / 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    have hxLt := inp.xLt
    rcases inp.signedEq with ⟨hlt, hn⟩ | ⟨hge, hn⟩ <;> rw [hn]
    · have hmsb : (BitVec.ofNat 32 x).msb = false := by
        simp [BitVec.msb_eq_toNat, Nat.mod_eq_of_lt hxLt]
        omega
      simp [BitVec.toNat_sshiftRight, BitVec.toNat_ofNat, hmsb, Nat.mod_eq_of_lt hxLt,
        Nat.div_eq_of_lt hxLt, Nat.shiftRight_eq_div_pow]
      omega
    · have hmsb : (BitVec.ofNat 32 x).msb = true := by
        simp [BitVec.msb_eq_toNat, Nat.mod_eq_of_lt hxLt]
        omega
      have hdiv : (2 ^ 64 - 2 ^ 32 + x) / 2 ^ 32 = 2 ^ 32 - 1 := by omega
      rw [hdiv]
      simp [BitVec.toNat_sshiftRight, BitVec.toNat_ofNat, hmsb, Nat.mod_eq_of_lt hxLt]
      omega
  have hnmod : n % 2 ^ 32 = x := by
    have hxLt := inp.xLt
    rcases inp.signedEq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  exact
    widePair_pure_exec ⟨tgt.ctx, tgt.a₀, tgt.a₁, tgt.mc, branch, tgt.rlo, tgt.rhi, n, tgt.fst₁, f2⟩
      ⟨hmc, by simp only [execPure, seqs, Option.bind_some, Flat.Operand.eval, branch, f2, f1],
        fun k h1' h2' => by simp [branch, pureWrites, seqs, h1', h2'], by
        simp only [f2, f1, Frame.set_slots, bounds.ne, ↓reduceIte, hnmod]
        exact inp.word, by
        dsimp only [f2, Flat.Frame.set]
        rw [ha1]
        simpa [↓reduceIte, Flat.BinOp.eval] using hsar⟩

/-- Evaluated 32-bit operand for narrow-to-wide unary operations. This is proof-only evidence. -/
private structure NwOperandReady (u : UnWideCtx) (mid : Alloc) (a : Flat.Operand)
    (fst₁ : Flat.State 32) : Prop where
  /-- input scalar fits in 4 bytes -/
  tySmall : u.ty.bytes .w32 ≤ 4
  /-- result scalar is 64-bit -/
  out64 : unResult u.op u.ty = .u64 ∨ unResult u.op u.ty = .i64
  /-- operand holds `u.x` as a 32-bit word -/
  word : a.eval fst₁.frame = BitVec.ofNat 32 u.x
  /-- operand's slots lie below `mid.nextSlot` -/
  below : ∀ m ∈ operandSlots a, m < mid.nextSlot

/-- Evaluated operand context for narrow-to-wide unary case analysis. This is data. -/
private structure NwEvalCtx where
  /-- wide unary operation context -/
  ctx : UnWideCtx
  /-- allocator state after operand evaluation -/
  mid : Alloc
  /-- lowered 32-bit operand -/
  operand : Flat.Operand
  /-- 32-bit Flat state after operand evaluation -/
  fst₁ : Flat.State 32

/-- Narrow-to-wide `.conv` and `.convW` cases on 32-bit targets satisfy `WideUnCaseOut`. -/
private theorem un_nw_conv {ec : NwEvalCtx} {target : Scalar} (ready : UnWideReady ec.ctx)
    (ops : NwOperandReady ec.ctx ec.mid ec.operand ec.fst₁)
    (hOp : ec.ctx.op = .conv target ∨ ec.ctx.op = .convW target) :
    ∃ n, WideUnCaseOut ec.ctx ec.mid (unNwBuilder ec.ctx.op ec.ctx.ty ec.operand) ec.fst₁ n := by
  have lx32 : ec.ctx.x < 2 ^ 32 := by
    have lx := ready.lx
    have htySmall := ops.tySmall
    cases hTy : ec.ctx.ty <;> simp [hTy, Scalar.bytes, Width.bytes] at htySmall <;>
      simp [hTy, Scalar.size, Width.w32] at lx <;>
      omega
  have applied := ready.applied
  have hout64 := ops.out64
  have hty_ne : ec.ctx.ty ≠ .u64 ∧ ec.ctx.ty ≠ .i64 := by
    have htySmall := ops.tySmall
    cases hTy : ec.ctx.ty <;> simp [hTy, Scalar.bytes] at htySmall <;> simp
  rcases hOp with hOp | hOp <;> rw [hOp] at applied hout64
  all_goals
    simp only [unResult] at hout64
    have hv :
      ec.ctx.val =
        .scalar target (Scalar.ofInt .w32 target (Scalar.toInt .w32 ec.ctx.ty ec.ctx.x)) := by
      first
      | ( simp only [Core.UnOp.apply] at applied
          split at applied <;> (try cases applied)
          exact (Option.some.inj applied).symm)
      | ( simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true] at applied
          split at applied <;> (try cases applied)
          exact (Option.some.inj applied).symm)
    obtain ⟨n, hOut⟩ := un_narrow_to_wide_val ⟨hout64, hty_ne, ready.lx, hv⟩
    refine
      ⟨n, by
        rw [hOp, unResult]
        exact hOut.valEq, by
        rw [hOp, unResult]
        exact hOut.nLt, fun rlo rhi a₀ a₁ mc hrlo_ge h1 h2 h3 hrNe hmc => ?_⟩
    rcases hOut.cases with ⟨hI32, hnx⟩ | ⟨hne, rfl, hx32⟩
    · exact
        un_nw_sign (tgt := ⟨ec.ctx.run.flat, ec.mid, a₀, a₁, rlo, rhi, ec.fst₁, mc⟩)
          ⟨lx32, hnx, ops.word, ops.below⟩ ⟨hrlo_ge, hrNe⟩
          (by simpa [hOp, unNwBuilder, hI32] using hmc)
    · exact
        un_nw_zero (tgt := ⟨ec.ctx.run.flat, ec.mid, a₀, a₁, rlo, rhi, ec.fst₁, mc⟩)
          ⟨hx32, ops.word⟩ hrNe (by simpa [hOp, unNwBuilder, hne] using hmc)

/-- Case analysis for narrow-to-wide unary operations on 32-bit targets. -/
private theorem un_nw_opCase {u : UnWideCtx} {mid : Alloc} {a : Flat.Operand} {fst₁ : Flat.State 32}
    (ready : UnWideReady u) (ops : NwOperandReady u mid a fst₁) :
    ∃ n, WideUnCaseOut u mid (unNwBuilder u.op u.ty a) fst₁ n := by
  have lx32 : u.x < 2 ^ 32 := by
    have lx := ready.lx
    have htySmall := ops.tySmall
    cases hTy : u.ty <;> simp [hTy, Scalar.bytes, Width.bytes] at htySmall <;>
      simp [hTy, Scalar.size, Width.w32] at lx <;>
      omega
  have applied := ready.applied
  have hout64 := ops.out64
  have htySmall := ops.tySmall
  cases hOp : u.op with
  | conv target =>
    rw [← hOp]
    exact un_nw_conv (ec := ⟨u, mid, a, fst₁⟩) ready ops (.inl hOp)
  | convW target =>
    rw [← hOp]
    exact un_nw_conv (ec := ⟨u, mid, a, fst₁⟩) ready ops (.inr hOp)
  | toU64 =>
    rw [hOp] at applied
    cases hTy : u.ty with
    | u64
    | i64 =>
      exfalso
      simp [hTy, Scalar.bytes] at htySmall
    | i32
    | u8
    | u32
    | usize
    | bool =>
      rw [hTy] at applied
      simp only [Core.UnOp.apply, Option.some.injEq] at applied
      exact
        ⟨u.x, by
          rw [hOp, unResult]
          exact applied.symm, by
          simp [hOp, unResult, Scalar.size]
          omega, fun rlo rhi a₀ a₁ mc h1 h2 h3 h4 hrNe hmc =>
          un_nw_zero (tgt := ⟨u.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) ⟨lx32, ops.word⟩ hrNe
            (by simpa [unNwBuilder] using hmc)⟩
  | not
  | toU8
  | toU8W
  | toUsize =>
    exfalso
    rw [hOp] at hout64
    rcases hout64 with h | h <;> simp [unResult] at h
    all_goals
      rw [h] at htySmall
      simp [Scalar.bytes] at htySmall

/-- Any slot referenced by an operand lowered via `atomOperand` lies below the allocator's new
`nextSlot`. -/
private theorem atomOperand_slots_below {alloc mid : Alloc} {arg : Atom}
    {opRes : Flat.Stmt × Flat.Operand} (inv : Inv run scope alloc st fst)
    (hOp : atomOperand scope arg alloc = .ok (opRes, mid)) :
    ∀ m ∈ operandSlots opRes.2, m < mid.nextSlot := by
  intro m hm
  cases hOpKind : opRes.2 with
  | imm _ => simp [hOpKind, operandSlots] at hm
  | slot k =>
    simp only [hOpKind, operandSlots, List.mem_singleton] at hm
    subst hm
    have hOpSlot : atomOperand scope arg alloc = .ok ((opRes.1, .slot m), mid) := by
      rw [← hOpKind]
      exact hOp
    exact atomOperand_below inv hOpSlot

/-- Unpacked components of a narrow-to-wide unary lowering. This is data. -/
private structure UnNwLowered where
  /-- lowered operand statement and operand -/
  opRes : Flat.Stmt × Flat.Operand
  /-- allocator state after `atomOperand` -/
  mid : Alloc
  /-- lowered `toDestWide` statement -/
  destCode : Flat.Stmt

/-- Proof obligations for `UnNwLowered`. This is proof-only evidence. -/
private structure UnNwLoweredOk (u : UnWideCtx) (l : UnNwLowered) : Prop where
  /-- operand lowering succeeds -/
  opOk : atomOperand u.low.scope u.arg u.low.before = .ok (l.opRes, l.mid)
  /-- destination lowering succeeds at `.w32` -/
  destOk :
    toDestWide .w32 (.scalar (unResult u.op u.ty)) u.low.dest (unNwBuilder u.op u.ty l.opRes.2)
        l.mid =
      .ok (l.destCode, u.low.after)
  /-- full code equals the tick, operand, and destination sequence -/
  codeEq : seqs [.tick 1, l.opRes.1, l.destCode] = u.low.code

/-- Unpack the `atomOperand` and `toDestWide` steps of a narrow-to-wide unary lowering. -/
private theorem un_nw_unpack (u : UnWideCtx) (ready : UnWideReady u)
    (hIn : ¬Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32) :
    ∃ l : UnNwLowered, UnNwLoweredOk u l := by
  have hlow := ready.before.lowered
  rw [lowerExp_un] at hlow
  delta Millipede.Lower.lowerUn at hlow
  have hInS : ¬u.low.scope.width.bytes < u.ty.bytes u.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hIn
  have hOutS : u.low.scope.width.bytes < (unResult u.op u.ty).bytes u.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hOut
  dsimp only at hlow
  simp only [hInS, ↓reduceIte] at hlow
  obtain ⟨opRes, mid, hOpStep⟩ := valBind_ok hlow
  have hRestOk :
    (do
          let c₂ ←
            toDestWide u.low.scope.width (.scalar (unResult u.op u.ty)) u.low.dest
                (unNwBuilder u.op u.ty opRes.2)
          pure (seqs [.tick 1, opRes.1, c₂]))
        mid =
      .ok (u.low.code, u.low.after) := by
    have rest := hOpStep.2
    cases hOp : u.op <;> simp only [hOp, unResult] at hOutS rest <;>
      simp only [hOutS, ↓reduceIte] at rest <;>
      exact rest
  obtain ⟨c₂, m₂, h2Step⟩ := valBind_ok hRestOk
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  have hScopeW := ready.before.inv.scopeWidth
  rw [hScopeW] at h2Step
  exact ⟨⟨opRes, mid, c₂⟩, hOpStep.1, h2Step.1, lowCode⟩

/-- A narrow-to-wide unary operation on a 32-bit target simulates. -/
private theorem un_sim_nw (u : UnWideCtx) (ready : UnWideReady u)
    (hIn : ¬Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32) :
    ∃ fuel,
      Finish u.run u.low.scope u.low.before u.chk.ty u.low.dest u.fst (.value u.val u.st.tick)
        (Flat.exec u.run.flat fuel u.low.code u.fst) := by
  obtain ⟨l, lOk⟩ := un_nw_unpack u ready hIn hOut
  have lowCode := lOk.codeEq
  simp only [seqs] at lowCode
  obtain ⟨fst₁, wOp⟩ :=
    atomOperand_word_out (req :=
      ⟨u.run, u.low.scope, u.low.before, l.mid, u.st.tick, { u.fst with cost := u.fst.cost + 1 },
        u.arg, u.ty, u.x⟩)
      ready.before.inv.tick lOk.opOk ready.vx
  have gBuilder : ∀ rlo rhi, Grows (unNwBuilder u.op u.ty l.opRes.2 rlo rhi) := fun _ _ => by
    cases u.op <;>
      first
      | exact grows_pure _
      | (by_cases h : u.ty == .i32 <;> simp [unNwBuilder, h, grows_pure])
  rw [← lowCode]
  refine
    ready.before.storesCharged ready.chkTy wOp.fresh
      ⟨valGrows_atomOperand lOk.opOk,
        grows_toDestWide .w32 (.scalar (unResult u.op u.ty)) u.low.dest
          (unNwBuilder u.op u.ty l.opRes.2) gBuilder _ _ _ lOk.destOk⟩
      (by simp) fun sReady => ?_
  have aw32 : l.opRes.2.eval fst₁.frame = BitVec.ofNat 32 u.x := by
    have h0 := wOp.word
    rw [word_w32_eq] at h0
    exact h0
  obtain ⟨n, hCase⟩ :=
    un_nw_opCase ready
      ⟨Nat.le_of_not_lt hIn, (width_w32_of_wide hOut).2, aw32,
        atomOperand_slots_below ready.before.inv.tick lOk.opOk⟩
  rw [hCase.valEq]
  obtain ⟨fst₂, charged, hToDest⟩ :=
    toDestWide_stored sReady hOut (by simp [Ty.admits, hCase.nLt]) hCase.makes lOk.destOk
  obtain ⟨wle, reach₂, stored⟩ := hToDest
  exact ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) wle, wOp.reach.seq reach₂, stored⟩

/-- Inputs for simulating a narrow-to-narrow unary operation at any target width. This is data. -/
private structure UnNarrowCtx (width : Width) where
  /-- the enclosing function run -/
  run : Run width
  /-- the lowered expression -/
  low : Lowered
  /-- the checked expression -/
  chk : Checked
  /-- the Core unary operator -/
  op : Core.UnOp
  /-- the input scalar type -/
  ty : Scalar
  /-- the operand atom -/
  arg : Atom
  /-- the Core state before the operation -/
  st : State
  /-- the Flat state before the operation -/
  fst : Flat.State width.bits
  /-- the input scalar's natural value -/
  x : Nat
  /-- the Core result value -/
  val : Val

/-- Proof obligations for simulating a narrow-to-narrow unary operation. This is proof-only
evidence. -/
private structure UnNarrowReady {width : Width} (u : UnNarrowCtx width) : Prop where
  /-- pre-state invariant for the unary operation -/
  before : Before u.run u.low u.chk (.un u.op u.ty u.arg) u.st u.fst
  /-- checked type equals `unResult u.op u.ty` -/
  chkTy : u.chk.ty = some (.scalar (unResult u.op u.ty))
  /-- operand atom evaluates to `.scalar u.ty u.x` -/
  vx : u.arg.eval width u.st.cells = some (.scalar u.ty u.x)
  /-- `u.x` fits in `u.ty` -/
  lx : u.x < u.ty.size width
  /-- Core's unary operator yields `u.val` -/
  applied : u.op.apply width u.ty u.x = some u.val
  /-- input scalar fits in one machine word -/
  inSmall : u.ty.bytes width ≤ width.bytes
  /-- result scalar fits in one machine word -/
  outSmall : (unResult u.op u.ty).bytes width ≤ width.bytes

/-- A narrow-to-narrow unary operation simulates via `un_reaches` and `toDest_stored`. -/
private theorem un_sim_nn {u : UnNarrowCtx width} (ready : UnNarrowReady u) :
    ∃ fuel,
      Finish u.run u.low.scope u.low.before u.chk.ty u.low.dest u.fst (.value u.val u.st.tick)
        (Flat.exec u.run.flat fuel u.low.code u.fst) := by
  have hInS : ¬u.low.scope.width.bytes < u.ty.bytes u.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact Nat.not_lt.2 ready.inSmall
  have hOutS : ¬u.low.scope.width.bytes < (unResult u.op u.ty).bytes u.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact Nat.not_lt.2 ready.outSmall
  have hlow := ready.before.lowered
  rw [lowerExp_un] at hlow
  delta Millipede.Lower.lowerUn at hlow
  dsimp only at hlow
  simp only [hInS, ↓reduceIte] at hlow
  obtain ⟨opRes, mid, hOpStep⟩ := valBind_ok hlow
  have rest := hOpStep.2
  have hRestOk :
    (do
          let c₂ ←
            toDest u.low.scope.width (.scalar (unResult u.op u.ty)) u.low.dest
                (unMake u.low.scope.width u.op u.ty opRes.2)
          pure (seqs [.tick 1, opRes.1, c₂]))
        mid =
      .ok (u.low.code, u.low.after) := by
    cases hOp : u.op <;> simp only [hOp, unResult] at hOutS rest <;>
      simp only [hOutS, ↓reduceIte] at rest <;>
      exact rest
  obtain ⟨c₂, m₂, h2Step⟩ := valBind_ok hRestOk
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨fst₁, wOp⟩ :=
    atomOperand_word_out (req :=
      ⟨u.run, u.low.scope, u.low.before, mid, u.st.tick, { u.fst with cost := u.fst.cost + 1 },
        u.arg, u.ty, u.x⟩)
      ready.before.inv.tick hOpStep.1 ready.vx
  obtain ⟨vEq, vLt, makes⟩ :=
    un_reaches (env := ⟨u.run.flat, fst₁, opRes.2, u.x, u.val⟩) (op := u.op) (ty := u.ty)
      ⟨ready.inSmall, ready.outSmall, wOp.word, ready.lx, ready.applied⟩
  have hvEq : u.val = .scalar (unResult u.op u.ty) (valNumber u.val) := vEq
  rw [← lowCode]
  refine
    ready.before.stores ready.chkTy wOp.fresh
      ⟨valGrows_atomOperand hOpStep.1,
        grows_toDest u.low.scope.width (.scalar (unResult u.op u.ty)) u.low.dest
          (unMake u.low.scope.width u.op u.ty opRes.2) _ _ _ h2Step.1⟩
      (by simp) fun sReady => ?_
  have h2W :
    toDest width (.scalar (unResult u.op u.ty)) u.low.dest (unMake width u.op u.ty opRes.2) mid =
      .ok (c₂, u.low.after) := by
    have hScopeW := ready.before.inv.scopeWidth
    rw [hScopeW] at h2Step
    exact h2Step.1
  obtain ⟨fst₂, reach₂, stored⟩ :=
    toDest_stored sReady (word := (unResult u.op u.ty).word width (valNumber u.val)) (v :=
      .scalar (unResult u.op u.ty) (valNumber u.val)) (by simp [Ty.admits, vLt])
      (by simp [wordOf, ready.outSmall]) makes h2W
  rw [hvEq]
  exact ⟨fst₂, wOp.reach.seq reach₂, stored⟩

/-- A unary operation simulates: its code computes the Core result, and `toDest` stores it. -/
public theorem un_sim (width : Width) (op : Core.UnOp) (ty : Scalar) (arg : Atom) :
    ExpSim width (.un op ty arg) := by
  intro run low chk st fst out before eval
  have chkTy := un_sim_chkTy before
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  cases hx : arg.evalScalar width st.cells ty with
  | none => simp [hx] at eval
  | some
    x =>
    obtain ⟨val, applied, hout_eq⟩ := Option.map_eq_some_iff.1 (by simpa [hx] using eval)
    subst hout_eq
    have vx := Atom.evalScalar_eval hx
    have lx := before.inv.tick.atom_lt vx
    by_cases hIn : width.bytes < ty.bytes width <;>
      by_cases hOut : width.bytes < (unResult op ty).bytes width
    · obtain ⟨rfl, -⟩ := width_w32_of_wide hIn
      exact
        un_sim_ww ⟨run, low, chk, op, ty, arg, st, fst, x, val⟩ ⟨before, chkTy, vx, lx, applied⟩ hIn
          hOut
    · obtain ⟨rfl, -⟩ := width_w32_of_wide hIn
      exact
        un_sim_wn ⟨run, low, chk, op, ty, arg, st, fst, x, val⟩ ⟨before, chkTy, vx, lx, applied⟩ hIn
          hOut
    · obtain ⟨rfl, -⟩ := width_w32_of_wide hOut
      exact
        un_sim_nw ⟨run, low, chk, op, ty, arg, st, fst, x, val⟩ ⟨before, chkTy, vx, lx, applied⟩ hIn
          hOut
    · exact
        un_sim_nn (u := ⟨run, low, chk, op, ty, arg, st, fst, x, val⟩)
          ⟨before, chkTy, vx, lx, applied, Nat.le_of_not_lt hIn, Nat.le_of_not_lt hOut⟩

end Millipede.Lower.Sim
