module

public import Millipede.Compile.LowerSimWideBin
public import Millipede.Compile.LowerSimControlProofs

/-!
# Proofs of the simulation of values

A term that computes a value runs code that changes only temporaries, then code that stores
the value at the destination, which `Before.stores` follows.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Shared store and wide-operand views -/

/-- Named projection of `Inv.pathValue` and its `Holds` witness. This is proof-only evidence. -/
public structure PathHoldsView {width : Width} (run : Run width) (scope : Scope) (st : State)
    (fst : Flat.State width.bits) (path : Path) (home : PathHome) (val : Val) (bytes : List UInt8) :
    Prop where
  /-- the path's storage fits in the address space -/
  fits : home.addr + home.ty.size width ≤ 2 ^ width.bits
  /-- Core's state maps `path` to `val` -/
  get : st.get path = some val
  /-- `bytes` encode `val` at `home.ty` -/
  enc : Ty.encodeIn width (homeIn run scope) home.ty val = some bytes
  /-- Flat memory holds `bytes` at `home.addr` -/
  read : fst.mem.readBytes home.addr bytes.length = bytes

/-- `Inv.pathValue` exposes the stored Core value, encoded bytes, and `PathHoldsView`. -/
public theorem Inv.pathValue_view {width : Width} {ctx : InvStateCtx width} {path : Path}
    {home : PathHome} (inv : Inv ctx.run ctx.scope ctx.alloc ctx.state ctx.flatState)
    (atHome : homeIn ctx.run ctx.scope path = some home) :
    ∃ val bytes, PathHoldsView ctx.run ctx.scope ctx.state ctx.flatState path home val bytes := by
  obtain ⟨fits, hEx⟩ := inv.pathValue atHome
  obtain ⟨val, get, holds⟩ := hEx
  obtain ⟨bytes, enc, read⟩ := holds
  exact ⟨val, bytes, fits, get, enc, read⟩

/-- Outcome of `copy_stored` bundled by name. This is proof-only evidence. -/
public structure CopyStoredOut {w : Width} (ctx : Flat.Ctx w.bits) (homeOf : Path → Option PathHome)
    (pre mid after : Alloc) (ty : Ty) (val : Val) (dest : Dest) (code : Flat.Stmt)
    (fst₁ fst₂ : Flat.State w.bits) (charged : Nat) : Prop where
  /-- the word-loop charge stays within the allocator's work growth -/
  workLe : mid.work + charged ≤ after.work
  /-- the copy code reaches `fst₂` with `charged` extra cost -/
  reach : Reaches ctx code fst₁ { fst₂ with cost := fst₂.cost + charged }
  /-- the destination holds `val` -/
  stored : Stored homeOf pre ty val fst₁ fst₂ dest

/-- Inputs for `copy_stored_view`. This is data. -/
public structure CopyStoredReq (w : Width) where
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
public theorem copy_stored_view {w : Width} (req : CopyStoredReq w) {pre : Alloc}
    (ready : CopyReady req.homeOf pre req.mid req.fst₁ req.ty req.val req.src req.dest)
    (hCopy : copy w req.ty req.src req.dest req.mid = .ok (req.code, req.after)) :
    ∃ fst₂ charged,
      CopyStoredOut req.ctx req.homeOf pre req.mid req.after req.ty req.val req.dest req.code
        req.fst₁ fst₂ charged := by
  obtain ⟨fst₂, charged, hRes⟩ := copy_stored (ctx := req.ctx) ready hCopy
  exact ⟨fst₂, charged, by constructor <;> grind⟩

/-- Outcome of `copy_stored_flat` bundled by name. This is proof-only evidence. -/
public structure CopyStoredFlatOut {w : Width} (ctx : Flat.Ctx w.bits)
    (homeOf : Path → Option PathHome) (pre : Alloc) (ty : Ty) (val : Val) (dest : Dest)
    (code : Flat.Stmt) (fst₁ fst₂ : Flat.State w.bits) : Prop where
  /-- the copy code reaches `fst₂` with no extra charge -/
  reach : Reaches ctx code fst₁ fst₂
  /-- the destination holds `val` -/
  stored : Stored homeOf pre ty val fst₁ fst₂ dest

/-- `copy_stored_flat` produces a named `CopyStoredFlatOut` bundle. -/
public theorem copy_stored_flat_view {w : Width} (req : CopyStoredReq w) {pre : Alloc}
    (ready : CopyReady req.homeOf pre req.mid req.fst₁ req.ty req.val req.src req.dest)
    (hCopy : copy w req.ty req.src req.dest req.mid = .ok (req.code, req.after))
    (flat : ∀ a o b p, req.src = .mem a o → req.dest = .mem b p → False) :
    ∃ fst₂,
      CopyStoredFlatOut req.ctx req.homeOf pre req.ty req.val req.dest req.code req.fst₁ fst₂ := by
  obtain ⟨fst₂, hRes⟩ := copy_stored_flat (ctx := req.ctx) ready hCopy flat
  exact ⟨fst₂, hRes.1, hRes.2⟩

/-- Shared inputs for projecting `SrcAt` hypotheses. This is data. -/
public structure SrcAtEnv (width : Width) where
  /-- enclosing path-home map -/
  homeOf : Path → Option PathHome
  /-- Flat state holding the source -/
  fst : Flat.State width.bits
  /-- type of the value -/
  ty : Ty
  /-- Core value held by the source -/
  val : Val

/-- Named projection of `SrcAt` on a `.word` source. This is proof-only evidence. -/
public structure SrcAtWordView {width : Width} (homeOf : Path → Option PathHome)
    (fst : Flat.State width.bits) (ty : Ty) (val : Val) (op : Flat.Operand) (word : Nat) :
    Prop where
  /-- the type admits `val` -/
  admits : ty.admits width val = true
  /-- `wordOf` computes `word` for `val` -/
  wordVal : wordOf width homeOf ty val = some word
  /-- the Flat operand evaluates to `word` -/
  opWord : op.eval fst.frame = BitVec.ofNat width.bits word

/-- `SrcAt` on a `.word` source exposes its admitted word witness in a `SrcAtWordView`. -/
public theorem srcAt_word_view {width : Width} {env : SrcAtEnv width} {op : Flat.Operand}
    (h : SrcAt env.homeOf env.fst env.ty env.val (.word op)) :
    ∃ word, SrcAtWordView env.homeOf env.fst env.ty env.val op word := by
  obtain ⟨word, hWord⟩ := h.2
  exact ⟨word, h.1, hWord.1, hWord.2⟩

/-- Named projection of `SrcAt` on a `.mem` source. This is proof-only evidence. -/
public structure SrcAtMemView {width : Width} (homeOf : Path → Option PathHome)
    (fst : Flat.State width.bits) (ty : Ty) (val : Val) (slot off : Nat) (bytes : List UInt8) :
    Prop where
  /-- `bytes` encode `val` at `ty` -/
  encoded : Ty.encodeIn width homeOf ty val = some bytes
  /-- nonempty encodings fit below `2 ^ width.bits` -/
  fits : 0 < bytes.length → (fst.frame.slots slot).toNat + off + bytes.length ≤ 2 ^ width.bits
  /-- memory is readable across the encoded span -/
  readable : fst.mem.readable ((fst.frame.slots slot).toNat + off) bytes.length = true
  /-- memory holds `bytes` at the source address -/
  readMem : fst.mem.readBytes ((fst.frame.slots slot).toNat + off) bytes.length = bytes

/-- `SrcAt` on a `.mem` source exposes its encoded bytes and memory view in a `SrcAtMemView`. -/
public theorem srcAt_mem_view {width : Width} {env : SrcAtEnv width} {slot off : Nat}
    (h : SrcAt env.homeOf env.fst env.ty env.val (.mem slot off)) :
    ∃ bytes, SrcAtMemView env.homeOf env.fst env.ty env.val slot off bytes := by
  obtain ⟨bytes, hBytes⟩ := h
  exact ⟨bytes, by constructor <;> grind⟩

/-- Execution inputs for projecting a charged Flat step into a `ChargedStepView`. This is data. -/
public structure ChargedStepReq (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- Flat statement being executed -/
  code : Flat.Stmt
  /-- starting Flat state -/
  fst : Flat.State w

/-- Named projection of a charged Flat execution step. This is proof-only evidence. -/
public structure ChargedStepView {w : Nat} (req : ChargedStepReq w) (fst' : Flat.State w)
    (charged : Nat) (bound : Nat → Prop) (post : Flat.State w → Prop) : Prop where
  /-- the charged work satisfies `bound` -/
  workLe : bound charged
  /-- `req.code` reaches `fst'` with `charged` extra cost -/
  reach : Reaches req.ctx req.code req.fst { fst' with cost := fst'.cost + charged }
  /-- the postcondition holds at `fst'` -/
  postOk : post fst'

/-- An existential charged-step witness yields a `ChargedStepView`. -/
public theorem chargedStep_view {w : Nat} {req : ChargedStepReq w} {bound : Nat → Prop}
    {post : Flat.State w → Prop}
    (h :
      ∃ fst' charged,
        bound charged ∧
          Reaches req.ctx req.code req.fst { fst' with cost := fst'.cost + charged } ∧ post fst') :
    ∃ fst' charged, ChargedStepView req fst' charged bound post := by
  obtain ⟨fst', charged, hStep⟩ := h
  exact ⟨fst', charged, by constructor <;> grind⟩

/-- Inputs for evaluating a lowered wide atom pair into a 32-bit Flat state. This is data. -/
public structure AtomWideQuery where
  /-- state invariant context before lowering the atom -/
  invCtx : InvStateCtx .w32
  /-- allocator state after lowering the atom -/
  after : Alloc
  /-- wide Core atom being lowered -/
  atom : Atom
  /-- lowered wide atom statement -/
  code : Flat.Stmt
  /-- low 32-bit operand -/
  lo : Flat.Operand
  /-- high 32-bit operand -/
  hi : Flat.Operand
  /-- scalar type of the atom -/
  scalar : Scalar
  /-- numeric value of the atom -/
  val : Nat

/-- Outcome of `atomWide_word` bundled by name. This is proof-only evidence. -/
public structure WideEvalOut (run : Run .w32) (alloc : Alloc) (code : Flat.Stmt)
    (lo hi : Flat.Operand) (n : Nat) (fst fst' : Flat.State 32) : Prop where
  /-- the wide atom code reaches `fst'` -/
  reach : Reaches run.flat code fst fst'
  /-- only temporaries above `alloc` changed -/
  fresh : OnlyFresh alloc fst fst'
  /-- the low operand holds the low word -/
  lo : lo.eval fst'.frame = BitVec.ofNat 32 (n % 2 ^ 32)
  /-- the high operand holds the high word -/
  hi : hi.eval fst'.frame = BitVec.ofNat 32 (n / 2 ^ 32)

/-- `atomWide_word` produces a named `WideEvalOut` bundle on 32-bit targets. -/
public theorem atomWide_word_out {query : AtomWideQuery}
    (inv :
      Inv query.invCtx.run query.invCtx.scope query.invCtx.alloc query.invCtx.state
        query.invCtx.flatState)
    (lowered :
      atomWide query.invCtx.scope query.atom query.invCtx.alloc =
        .ok ((query.code, query.lo, query.hi), query.after))
    (value : query.atom.eval .w32 query.invCtx.state.cells = some (.scalar query.scalar query.val))
    (wide : Width.w32.bytes < query.scalar.bytes .w32) :
    ∃ fst',
      WideEvalOut query.invCtx.run query.invCtx.alloc query.code query.lo query.hi query.val
        query.invCtx.flatState fst' := by
  obtain ⟨fst', hReach, hRest⟩ :=
    atomWide_word inv (call :=
      ⟨query.atom, query.scalar, query.val, query.code, query.lo, query.hi, query.after⟩)
      ⟨lowered, value, wide⟩
  obtain ⟨hFresh, hLo, hHi⟩ := hRest
  exact ⟨fst', hReach, hFresh, by simpa [Width.w32] using hLo, by simpa [Width.w32] using hHi⟩

/-- Evaluated operand phase ready to commit a scalar result to `low.dest`. Proof-only evidence. -/
private structure ScalarCommit {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (e : Exp) (st : State) (fst fst₁ : Flat.State width.bits) (mid : Alloc) (s : Scalar) (n : Nat)
    (code rest : Flat.Stmt) : Prop where
  /-- pre-state invariant for the expression -/
  before : Before run low chk e st fst
  /-- checked expression type is `.scalar s` -/
  chkTy : chk.ty = some (.scalar s)
  /-- operand evaluation touches only temporaries above `low.before` -/
  fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁
  /-- allocator grew across operand evaluation -/
  grows₁ : Alloc.Grows low.before mid
  /-- allocator grew across destination lowering -/
  grows₂ : Alloc.Grows mid low.after
  /-- numeric result fits in `s` -/
  inRange : n < s.size width
  /-- prepends operand evaluation to the destination store statement -/
  seqDest :
    ∀ fst₂,
      Reaches run.flat code fst₁ fst₂ → Reaches run.flat rest { fst with cost := fst.cost + 1 } fst₂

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
-- readability-allow: binders (public LowerSimValueProofs API called by LowerCtExpr, LowerSimBuild, LowerSimChecked, LowerSimPlace)
public theorem Before.start {width : Width} {run : Run width} {st : State}
    {fst : Flat.State width.bits} {low : Lowered} {chk : Checked} {e : Exp} {ty : Ty}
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
public theorem Before.storesCharged {width : Width} {run : Run width} {st : State} {low : Lowered}
    {chk : Checked} {e : Exp} {v : Val} {fst fst₁ : Flat.State width.bits} {ty : Ty} {mid : Alloc}
    {rest : Flat.Stmt} (before : Before run low chk e st fst) (typed : chk.ty = some ty)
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
  obtain ⟨fst₂, charged, sOut⟩ :=
    chargedStep_view (req := ⟨run.flat, rest, { fst with cost := fst.cost + 1 }⟩) (store ready)
  rw [typed]
  refine
    finish_after_tick
      ⟨run, low.scope, low.before, some ty, low.dest, fst,
        { fst₂ with cost := fst₂.cost + charged }, .value v st.tick, rest⟩
      sOut.reach
      (((stored_finish ready sOut.postOk unit).after
            ⟨fresh.keeps, grows.1, start.inv.allocated, fun _ _ => keep.2⟩).charge
        ?_)
  -- the word loops are paid for by the term's step
  simpa [sOut.postOk.cost, fresh.cost, State.tick, Outcome.value] using
    charge_le before.inv.cost (Nat.le_trans sOut.workLe before.workFits)

/-- `Before.storesCharged` for code that charges nothing after the tick. -/
-- readability-allow: binders (public LowerSimValueProofs API called by LowerSimChecked, LowerSimPlace)
public theorem Before.stores {width : Width} {run : Run width} {st : State} {low : Lowered}
    {chk : Checked} {e : Exp} {v : Val} {fst fst₁ : Flat.State width.bits} {ty : Ty} {mid : Alloc}
    {rest : Flat.Stmt} (before : Before run low chk e st fst) (typed : chk.ty = some ty)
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

section

variable {width : Width} {run : Run width} {low : Lowered} {chk : Checked} {e : Exp} {st : State}
  {fst fst₁ : Flat.State width.bits} {mid : Alloc} {s : Scalar} {n : Nat} {code rest : Flat.Stmt}

/-- Commits a word-sized scalar result via `toDest_stored` directly into `Finish`. -/
private theorem ScalarCommit.toNarrow {make : Nat → Flat.Stmt}
    (c : ScalarCommit run low chk e st fst fst₁ mid s n code rest)
    (small : s.bytes width ≤ width.bytes)
    (hDest : toDest low.scope.width (.scalar s) low.dest make mid = .ok (code, low.after))
    (makes :
      ∀ t,
        Reaches run.flat (make t) fst₁
          { fst₁ with frame := fst₁.frame.set t (BitVec.ofNat width.bits (s.word width n)) }) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst (.value (.scalar s n) st.tick)
        (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  refine c.before.stores c.chkTy c.fresh ⟨c.grows₁, c.grows₂⟩ (by simp) fun ready => ?_
  have hDestW : toDest width (.scalar s) low.dest make mid = .ok (code, low.after) := by
    simpa only [c.before.inv.scopeWidth] using hDest
  obtain ⟨fst₂, reach₂, stored⟩ :=
    toDest_stored ready (word := s.word width n) (v := .scalar s n)
      ⟨by simp [Ty.admits, c.inRange], by simp [wordOf, small], makes, hDestW⟩
  exact ⟨fst₂, c.seqDest fst₂ reach₂, stored⟩

end

section

variable {run : Run .w32} {low : Lowered} {chk : Checked} {e : Exp} {st : State}
  {fst fst₁ : Flat.State 32} {mid : Alloc} {s : Scalar} {n : Nat} {code rest : Flat.Stmt}

/-- Commits a 64-bit scalar result on a 32-bit target via `toDestWide_stored` into `Finish`. -/
private theorem ScalarCommit.toWide {make : Nat → Nat → M Flat.Stmt}
    (c : ScalarCommit run low chk e st fst fst₁ mid s n code rest)
    (wide : Width.w32.bytes < s.bytes .w32)
    (hDest : toDestWide low.scope.width (.scalar s) low.dest make mid = .ok (code, low.after))
    (makes :
      ∀ rlo rhi a₀ a₁ mc,
        mid.nextSlot ≤ rlo →
          mid.nextSlot ≤ rhi →
          rlo < a₀.nextSlot →
          rhi < a₀.nextSlot →
          rlo ≠ rhi →
          make rlo rhi a₀ = .ok (mc, a₁) →
          ∃ fst' charged, WideBuilderStep run.flat a₀ a₁ mc rlo rhi n fst₁ fst' charged) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst (.value (.scalar s n) st.tick)
        (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  refine c.before.storesCharged c.chkTy c.fresh ⟨c.grows₁, c.grows₂⟩ (by simp) fun ready => ?_
  have hDestW : toDestWide .w32 (.scalar s) low.dest make mid = .ok (code, low.after) := by
    simpa only [c.before.inv.scopeWidth] using hDest
  obtain ⟨fst₂, charged, tdOut⟩ :=
    toDestWide_stored ready ⟨wide, by simp [Ty.admits, c.inRange], makes, hDestW⟩
  exact
    ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) tdOut.workLe, c.seqDest _ tdOut.reach,
      tdOut.stored⟩

end

/-! ## Atoms -/

/-- A value of `Unit` that a source holds is `()`. -/
public theorem SrcAt.unit {width : Width} {fst : Flat.State width.bits}
    {homeOf : Path → Option PathHome} {src : Src} {v : Val} (h : SrcAt homeOf fst .unit v src) :
    v = .unit := by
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

section

variable {width : Width} {base : ExpSimCtx width} {a : Atom} {mid : Alloc} {code : Flat.Stmt}
  {src : Src} {ty t : Ty}

/-- An `atomSrc` source is apart from any pre-existing pair destination slot. -/
private theorem atomSrc_pair_apart
    (before : Before base.run base.low base.chk (.atom a) base.state base.flatState)
    (chkTy : base.chk.ty = some t)
    (srcOk : atomSrc base.low.scope a base.low.before = .ok ((code, src, ty), mid)) :
    (∀ lo hi g, src = .wide lo hi → base.low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ slot off g, src = .mem slot off → base.low.dest = .pair g → slot ≠ g) := by
  cases a with
  | unit =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at srcOk
    rw [← srcOk.1.2.1]
    exact ⟨nofun, nofun⟩
  | lit _ _ =>
    simp only [atomSrc] at srcOk
    split at srcOk <;>
      · simp only [M.pure_ok, Prod.mk.injEq] at srcOk
        rw [← srcOk.1.2.1]
        exact
          ⟨fun _ _ _ h _ => by
            cases h
            try exact nofun, nofun⟩
  | var idx =>
    simp only [atomSrc, varSrc] at srcOk
    cases hv : base.low.scope.vars[idx]? with
    | none => simp [hv] at srcOk
    | some var =>
      simp only [hv] at srcOk
      cases home : var.home with
      | none =>
        simp only [home, M.pure_ok, Prod.mk.injEq] at srcOk
        rw [← srcOk.1.2.1]
        exact ⟨nofun, nofun⟩
      | frame _ =>
        have hPure := simFresh_bind_ok (by simpa only [home] using srcOk)
        simp only [M.pure_ok, Prod.mk.injEq] at hPure
        rw [← hPure.1.2.1]
        refine ⟨nofun, fun _ _ g hs hd => ?_⟩
        cases hs
        have g_lt := ((before.dest t chkTy).below g (by simp [hd, destSlots])).1
        omega
      | slot n =>
        simp only [home, M.pure_ok, Prod.mk.injEq] at srcOk
        rw [← srcOk.1.2.1]
        cases hty : var.ty <;> simp only [Ty.isWide]
        case scalar
          s =>
          by_cases hwide : base.low.scope.width.bytes < s.bytes base.low.scope.width
          · simp only [hwide, decide_true, ↓reduceIte]
            refine ⟨fun _ _ g hs hd heq => ?_, nofun⟩
            cases hs
            cases heq
            have hwideW : Ty.isWide width var.ty = true := by
              simpa [hty, Ty.isWide, ← before.inv.scopeWidth] using hwide
            exact
              (before.dest t chkTy).fresh.1 (n + 1) (by simp [hd, destSlots]) _
                (List.mem_of_getElem? (cellsOf_var (run := base.run) hv))
                (by simp [varCell, home, hwideW, Cell.slots])
          · simp only [hwide, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨nofun, nofun⟩
        all_goals exact ⟨nofun, nofun⟩

end

/-- An atom simulates by running its source code and copying the value into the destination. -/
public theorem atom_sim (width : Width) (a : Atom) : ExpSim width (.atom a) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_atom] at lowered
  obtain ⟨srcRes, mid, hSrc⟩ := simBind_ok lowered
  obtain ⟨srcCode, srcKind, srcTy⟩ := srcRes
  obtain ⟨copyCode, afterCopy, hCopy⟩ := simBind_ok hSrc.2
  obtain ⟨lowCode, afterEq⟩ := M.pure_ok.1 hCopy.2
  subst afterEq
  have typedH := before.typed
  simp only [Check.typeOf] at typedH
  obtain ⟨t, typed, chkTyPure⟩ := simExBind_ok typedH
  have chkTy : some t = chk.ty := Except.ok.inj chkTyPure
  obtain rfl : srcTy = t :=
    atomSrc_typed before.agrees ⟨a, t, low.before, mid, srcCode, srcKind, srcTy⟩ typed hSrc.1
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨val, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  obtain ⟨fst₁, found⟩ := atomSrc_found before.inv.tick hSrc.1 value
  rw [← lowCode]
  refine
    before.storesCharged chkTy.symm found.fresh
      ⟨grows_atomSrc low.scope a low.before (srcCode, srcKind, srcTy) mid hSrc.1,
        grows_copy low.scope.width srcTy srcKind low.dest _ _ _ hCopy.1⟩
      (fun unit => by
        have hUnit := found.holds
        rw [unit] at hUnit
        exact hUnit.unit)
      fun ready => ?_
  have copyOk : copy width srcTy srcKind low.dest mid = .ok (copyCode, low.after) := by
    rw [← before.inv.scopeWidth]
    exact hCopy.1
  have pairApart := atomSrc_pair_apart (base := ⟨run, low, chk, st, fst⟩) before chkTy.symm hSrc.1
  obtain ⟨fst₂, charged, cOut⟩ :=
    copy_stored_view
      ⟨run.flat, homeIn run low.scope, mid, low.after, srcTy, val, srcKind, low.dest, copyCode,
        fst₁⟩
      (found.copyReady ready pairApart) copyOk
  have hWork := cOut.workLe
  dsimp only at hWork
  have hG := (grows_atomSrc low.scope a low.before (srcCode, srcKind, srcTy) mid hSrc.1).work
  exact ⟨fst₂, charged, by omega, found.reach.seq cOut.reach, cOut.stored⟩

/-- Every scalar is below `2 ^ 64` on a 64-bit target. -/
public theorem Scalar.size_le_64 {width : Width} (bits : width.bits = 64) (s : Scalar) :
    s.size width ≤ 2 ^ 64 := by cases s <;> simp [Scalar.size, bits]

section

variable {width : Width} {op : Core.BinOp} {ty : Scalar} {x y : Nat} {v : Val}

/-- A binary operation on numbers of its type gives a scalar of its result type. -/
private theorem BinOp.apply_fits (h : op.apply width ty x y = some v) (hx : x < ty.size width)
    (hy : y < ty.size width) :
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

end

section

variable {width : Width} {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
  {cell : Cell} {s s' : Scalar} {n : Nat}

/-- A cell that holds a scalar holds a number below its type's size. -/
private theorem holds_scalar_lt (h : Holds width homeOf fst cell (.scalar s n)) :
    n < s.size width := by
  rcases cell with ⟨cty, cplace, _⟩
  cases cplace with
  | none => simp [Holds] at h
  | pair
    _ =>
    cases cty <;> simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    grind
  | slot _ =>
    cases cty <;> simp [Holds, Ty.admits] at h
    simpa [← h.1.1] using h.1.2
  | mem _ =>
    obtain ⟨_, enc, -⟩ := h
    cases cty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at enc
    split at enc <;> cases enc
    next hMatch => simpa [← hMatch.1] using hMatch.2

/-- A cell of a scalar type that holds a scalar holds one of its type. -/
private theorem holds_scalar_ty (h : Holds width homeOf fst cell (.scalar s' n))
    (ty : cell.ty = .scalar s) : s' = s := by
  rcases cell with ⟨cty, cp, _⟩
  dsimp only at ty
  subst ty
  cases cp with
  | none => cases h.1
  | pair _ => exact h.1.symm
  | slot _ =>
    simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.symm
  | mem _ =>
    obtain ⟨_, enc, -⟩ := h
    simp only [Ty.encodeIn, Ty.encode] at enc
    split at enc <;> cases enc
    exact ‹s = s' ∧ _›.1.symm

end

/-- An atom the checker gives a scalar type has a scalar of that type as its value. -/
-- readability-allow: binders (public LowerSimValueProofs API called by LowerCtExpr)
public theorem Inv.atom_scalar {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ctx : Check.Ctx}
    (agrees : Agrees scope ctx) {a : Atom} {s s' : Scalar} {n : Nat}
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
    refine holds_scalar_ty (inv.cells.2 idx _ _ (cellsOf_var hv) value) ?_
    dsimp only [varCell]
    split <;> (try split) <;> (try split) <;> simp [← same, typed]

/-- An atom whose value is a scalar has a number below its type's size. -/
-- readability-allow: binders (public LowerSimValueProofs API called by LowerCtExpr, LowerSimChecked, LowerSimPlace)
public theorem Inv.atom_lt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {a : Atom}
    {s : Scalar} {n : Nat} (value : a.eval width st.cells = some (.scalar s n)) :
    n < s.size width := by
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
    exact holds_scalar_lt (inv.cells.2 idx _ _ (List.getElem?_eq_getElem lt) value)

/-- A word-slot source produced by `atomSrc` lies below the allocator's `nextSlot`. -/
private theorem atomSrc_word_slot_below {width : Width} {q : AtomWordQuery width} {ty : Ty}
    {k : Nat}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (srcOk :
      atomSrc q.invCtx.scope q.atom q.invCtx.alloc = .ok ((q.code, .word (.slot k), ty), q.after)) :
    k < q.after.nextSlot := by
  cases hAtom : q.atom with
  | unit => simp [hAtom, atomSrc, M.pure_ok] at srcOk
  | lit =>
    simp only [hAtom, atomSrc] at srcOk
    split at srcOk <;> simp [M.pure_ok] at srcOk
  | var idx =>
    simp only [hAtom, atomSrc, varSrc] at srcOk
    cases hv : q.invCtx.scope.vars[idx]? with
    | none => simp [hv] at srcOk
    | some var =>
      simp only [hv] at srcOk
      cases home : var.home with
      | none => simp [home, M.pure_ok] at srcOk
      | frame _ =>
        have hPure := simFresh_bind_ok (by simpa only [home] using srcOk)
        simp [M.pure_ok] at hPure
      | slot m =>
        simp only [home, M.pure_ok, Prod.mk.injEq] at srcOk
        have hSrc := srcOk.1.2.1
        rw [← srcOk.2]
        have hCell : m ∈ (varCell width q.invCtx.run.dataAddr var).slots ∧ k = m := by
          cases hty : var.ty <;> simp only [hty, Ty.isWide, varCell, home, Cell.slots] at hSrc ⊢
          case slice => cases hSrc
          case scalar
            s =>
            by_cases hw : q.invCtx.scope.width.bytes < s.bytes q.invCtx.scope.width
            · simp [hw] at hSrc
            · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, Src.word.injEq,
                Flat.Operand.slot.injEq] at hSrc
              simp [← inv.scopeWidth, hw, hSrc.symm]
          all_goals
            simp only [Bool.false_eq_true, ↓reduceIte, Src.word.injEq,
              Flat.Operand.slot.injEq] at hSrc
            simp [hSrc.symm]
        rw [hCell.2]
        exact
          (inv.allocated.slots m
              (List.mem_flatMap.2
                ⟨_, List.mem_of_getElem? (cellsOf_var (run := q.invCtx.run) hv), hCell.1⟩)).1

/-- Inputs and outputs of an `atomOperand` call returning a slot operand. This is data. -/
public structure AtomSlotCall where
  /-- atom being lowered -/
  atom : Atom
  /-- emitted Flat statement -/
  code : Flat.Stmt
  /-- returned slot index -/
  slot : Nat
  /-- allocator state after `atomOperand` -/
  after : Alloc

/-- The slot `atomOperand` gives an atom was allocated before the lowering after it. -/
public theorem atomOperand_below {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (call : AtomSlotCall)
    (lowered :
      atomOperand c.scope call.atom c.alloc = .ok ((call.code, .slot call.slot), call.after)) :
    call.slot < call.after.nextSlot := by
  simp only [atomOperand] at lowered
  obtain ⟨srcRes, mid, hSrc⟩ := simBind_ok lowered
  obtain ⟨srcCode, srcKind, srcTy⟩ := srcRes
  have rest := hSrc.2
  cases hKind : srcKind with
  | word op =>
    rw [hKind] at rest
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 rest
    rw [← hAfter]
    have hOp : op = .slot call.slot := congrArg Prod.snd hPair
    subst hOp
    have hSrcEq :
      atomSrc c.scope call.atom c.alloc = .ok ((srcCode, .word (.slot call.slot), srcTy), mid) := by
      simpa only [← hKind] using hSrc.1
    exact
      atomSrc_word_slot_below (q := ⟨c, mid, call.atom, srcCode, .slot call.slot, .u8, 0⟩) inv
        hSrcEq
  | mem slot off =>
    rw [hKind] at rest
    have hAfterFresh := simFresh_bind_ok rest
    obtain ⟨copyCode, afterCopy, hCopy⟩ := simBind_ok hAfterFresh
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hCopy.2
    rw [← hAfter]
    have hSlot : mid.nextSlot = call.slot := Flat.Operand.slot.inj (congrArg Prod.snd hPair)
    have hGrows :=
      (grows_copy c.scope.width srcTy (.mem slot off) (.slot mid.nextSlot) _ _ _ hCopy.1).slots
    simp only at hGrows
    omega
  | _ =>
    rw [hKind] at rest
    simp at rest

/-! ## Binary operations -/

/-- An atom with a scalar number has that scalar as its value. -/
public theorem Atom.evalScalar_eval {width : Width} {a : Atom} {s : Scalar} {cells : List Val}
    {x : Nat} (h : a.evalScalar width cells s = some x) :
    a.eval width cells = some (.scalar s x) := by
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

/-- Pair of scalar atoms evaluated against a Core cell list. This is data. -/
public structure ScalarPair where
  /-- target word width -/
  width : Width
  /-- scalar type expected for both atoms -/
  scalar : Scalar
  /-- Core variable cells -/
  cells : List Val
  /-- left atom -/
  lhs : Atom
  /-- right atom -/
  rhs : Atom

/-- Two atoms that both have scalar numbers give those numbers to what is computed from them. -/
public theorem evalScalar_both {α : Type} (pair : ScalarPair) {f : Nat → Nat → Option α} {out : α}
    (h :
      (match pair.lhs.evalScalar pair.width pair.cells pair.scalar,
          pair.rhs.evalScalar pair.width pair.cells pair.scalar with
        | some x, some y => f x y
        | _, _ => none) =
        some out) :
    ∃ x y, EvalScalarBoth pair.width pair.cells pair.scalar pair.lhs pair.rhs f out x y := by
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

/-- Data describing two sequential `atomOperand` lowerings and their scalar values. This is
data. -/
public structure OperandsQuery where
  /-- allocator after lowering the first operand -/
  mid : Alloc
  /-- allocator after lowering the second operand -/
  after : Alloc
  /-- scalar type of both atoms -/
  scalar : Scalar
  /-- first atom -/
  lhs : Atom
  /-- second atom -/
  rhs : Atom
  /-- Flat code for the first operand -/
  code₁ : Flat.Stmt
  /-- Flat code for the second operand -/
  code₂ : Flat.Stmt
  /-- first lowered operand -/
  op₁ : Flat.Operand
  /-- second lowered operand -/
  op₂ : Flat.Operand
  /-- numeric value of the first atom -/
  val₁ : Nat
  /-- numeric value of the second atom -/
  val₂ : Nat

/-- Proof obligations for `operands_reach`. This is proof-only evidence. -/
public structure OperandsQueryOk {width : Width} (c : InvStateCtx width) (q : OperandsQuery) :
    Prop where
  /-- first `atomOperand` succeeds -/
  lowered₁ : atomOperand c.scope q.lhs c.alloc = .ok ((q.code₁, q.op₁), q.mid)
  /-- second `atomOperand` succeeds -/
  lowered₂ : atomOperand c.scope q.rhs q.mid = .ok ((q.code₂, q.op₂), q.after)
  /-- first atom evaluates to `q.val₁` -/
  eval₁ : q.lhs.evalScalar width c.state.cells q.scalar = some q.val₁
  /-- second atom evaluates to `q.val₂` -/
  eval₂ : q.rhs.evalScalar width c.state.cells q.scalar = some q.val₂

/-- The code of two scalar operands runs one after the other, and both keep their words. -/
public theorem operands_reach {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) {q : OperandsQuery}
    (ok : OperandsQueryOk c q) :
    ∃ fst',
      OperandsReached c.run c.alloc q.code₁ q.code₂ q.op₁ q.op₂ q.scalar q.val₁ q.val₂ c.flatState
        fst' := by
  have g₁ := simGrows_atomOperand ok.lowered₁
  obtain ⟨fst₁, w₁⟩ :=
    atomOperand_word_view ⟨c, q.mid, q.lhs, q.code₁, q.op₁, q.scalar, q.val₁⟩ inv ok.lowered₁
      (Atom.evalScalar_eval ok.eval₁)
  obtain ⟨fst₂, w₂⟩ :=
    atomOperand_word_view
      ⟨⟨c.run, c.scope, q.mid, c.state, fst₁⟩, q.after, q.rhs, q.code₂, q.op₂, q.scalar, q.val₂⟩
      ((w₁.fresh.inv inv).realloc (inv.allocated.grow g₁)) ok.lowered₂
      (Atom.evalScalar_eval ok.eval₂)
  refine
    ⟨fst₂, fun _ _ r => Reaches.seq w₁.reach (Reaches.seq w₂.reach r),
      Reaches.seq w₁.reach w₂.reach, w₁.fresh.trans (w₂.fresh.mono g₁.slots), ?_, w₂.word⟩
  cases ha : q.op₁ with
  | imm _ =>
    rw [ha] at w₁
    exact w₁.word
  | slot k =>
    have aw := w₁.word
    rw [ha] at aw
    have hlow₁ := ok.lowered₁
    rw [ha] at hlow₁
    simp only [Flat.Operand.eval] at aw ⊢
    rw [w₂.fresh.slots k (atomOperand_below inv ⟨q.lhs, q.code₁, k, q.mid⟩ hlow₁), aw]

/-- Checked type of a binary operation matches `binResult op ty`. -/
private theorem bin_sim_chkTy {width : Width} {ctx : ExpSimCtx width} {op : Core.BinOp}
    {ty : Scalar} {lhs rhs : Atom}
    (before : Before ctx.run ctx.low ctx.chk (.bin op ty lhs rhs) ctx.state ctx.flatState) :
    ctx.chk.ty = some (.scalar (binResult op ty)) := by
  have hTyped := before.typed
  simp only [Check.typeOf] at hTyped
  obtain ⟨_, _, hAfterLhs⟩ := simExBind_ok hTyped
  obtain ⟨_, _, hAfterRhs⟩ := simExBind_ok hAfterLhs
  obtain ⟨t, typed, eqPure⟩ := simExBind_ok hAfterRhs
  have eq : some t = ctx.chk.ty := Except.ok.inj eqPure
  cases op <;> simp only [Check.binTy] at typed <;> (try split at typed) <;>
    simp only [Except.ok.injEq, reduceCtorEq] at typed <;>
    cases typed <;>
    simp only [binResult, eq]

/-- Shared unpacked data for simulating a binary operation. This is data. -/
private structure BinStart (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- the Core binary operator -/
  op : Core.BinOp
  /-- the operand scalar type -/
  ty : Scalar
  /-- the left operand atom -/
  lhs : Atom
  /-- the right operand atom -/
  rhs : Atom
  /-- the left scalar value -/
  lhsVal : Nat
  /-- the right scalar value -/
  rhsVal : Nat
  /-- the Core result value -/
  val : Val

/-- Shared unpacked proof obligations for simulating a binary operation. This is proof-only
evidence. -/
private structure BinStartOk {width : Width} (b : BinStart width) : Prop where
  /-- pre-state invariant for the binary operation -/
  before :
    Before b.base.run b.base.low b.base.chk (.bin b.op b.ty b.lhs b.rhs) b.base.state
      b.base.flatState
  /-- checked type equals `binResult b.op b.ty` -/
  chkTy : b.base.chk.ty = some (.scalar (binResult b.op b.ty))
  /-- left atom evaluates to `b.lhsVal` -/
  lhsEval : b.lhs.evalScalar width b.base.state.cells b.ty = some b.lhsVal
  /-- right atom evaluates to `b.rhsVal` -/
  rhsEval : b.rhs.evalScalar width b.base.state.cells b.ty = some b.rhsVal
  /-- Core binary operator produces `b.val` -/
  applied : b.op.apply width b.ty b.lhsVal b.rhsVal = some b.val
  /-- `b.lhsVal` fits in `b.ty` -/
  lhsLt : b.lhsVal < b.ty.size width
  /-- `b.rhsVal` fits in `b.ty` -/
  rhsLt : b.rhsVal < b.ty.size width
  /-- `b.val` is a scalar of `binResult b.op b.ty` -/
  valEq : b.val = .scalar (binResult b.op b.ty) (valNumber b.val)
  /-- `valNumber b.val` fits in `binResult b.op b.ty` -/
  valLt : valNumber b.val < (binResult b.op b.ty).size width

/-- Two sequential `atomWide` lowerings on a 32-bit target. This is data. -/
public structure WideAtomPair where
  /-- code for the left wide operand -/
  lhsCode : Flat.Stmt
  /-- low 32-bit operand of the left value -/
  alo : Flat.Operand
  /-- high 32-bit operand of the left value -/
  ahi : Flat.Operand
  /-- allocator after lowering the left operand -/
  afterLhs : Alloc
  /-- code for the right wide operand -/
  rhsCode : Flat.Stmt
  /-- low 32-bit operand of the right value -/
  blo : Flat.Operand
  /-- high 32-bit operand of the right value -/
  bhi : Flat.Operand
  /-- allocator after lowering both operands -/
  afterRhs : Alloc

/-- Proof obligations for `evalWidePair`. This is proof-only evidence. -/
public structure WideAtomPairOk (c : InvStateCtx .w32) (lhs rhs : Atom) (ty : Scalar)
    (lhsVal rhsVal : Nat) (p : WideAtomPair) : Prop where
  /-- left `atomWide` succeeds -/
  low₁ : atomWide c.scope lhs c.alloc = .ok ((p.lhsCode, p.alo, p.ahi), p.afterLhs)
  /-- right `atomWide` succeeds -/
  low₂ : atomWide c.scope rhs p.afterLhs = .ok ((p.rhsCode, p.blo, p.bhi), p.afterRhs)
  /-- left atom evaluates to `lhsVal` -/
  eval₁ : lhs.evalScalar .w32 c.state.cells ty = some lhsVal
  /-- right atom evaluates to `rhsVal` -/
  eval₂ : rhs.evalScalar .w32 c.state.cells ty = some rhsVal
  /-- scalar type is 64-bit -/
  ty64 : ty = .u64 ∨ ty = .i64

/-- Outcome of evaluating two 64-bit operands sequentially on a 32-bit target. This is proof-only
evidence. -/
public structure WidePairEval (c : InvStateCtx .w32) (ty : Scalar) (lhsVal rhsVal : Nat)
    (p : WideAtomPair) (fst₂ : Flat.State 32) : Prop where
  /-- scalar type is 64-bit -/
  ty64 : ty = .u64 ∨ ty = .i64
  /-- allocator grows across the first operand -/
  growsLhs : Alloc.Grows c.alloc p.afterLhs
  /-- allocator grows across the second operand -/
  growsRhs : Alloc.Grows p.afterLhs p.afterRhs
  /-- both operand statements precede any continuation from `fst₂` -/
  reach :
    ∀ rest fst',
      Reaches c.run.flat rest fst₂ fst' →
        Reaches c.run.flat (.seq p.lhsCode (.seq p.rhsCode rest)) c.flatState fst'
  /-- the two operand statements alone reach `fst₂` -/
  reachPair : Reaches c.run.flat (.seq p.lhsCode p.rhsCode) c.flatState fst₂
  /-- only temporaries above `c.alloc` changed -/
  fresh : OnlyFresh c.alloc c.flatState fst₂
  /-- left low operand slots lie below `p.afterRhs.nextSlot` -/
  aloBelow : ∀ m ∈ operandSlots p.alo, m < p.afterRhs.nextSlot
  /-- left high operand slots lie below `p.afterRhs.nextSlot` -/
  ahiBelow : ∀ m ∈ operandSlots p.ahi, m < p.afterRhs.nextSlot
  /-- right low operand slots lie below `p.afterRhs.nextSlot` -/
  bloBelow : ∀ m ∈ operandSlots p.blo, m < p.afterRhs.nextSlot
  /-- right high operand slots lie below `p.afterRhs.nextSlot` -/
  bhiBelow : ∀ m ∈ operandSlots p.bhi, m < p.afterRhs.nextSlot
  /-- `lhsVal < 2 ^ 64` -/
  lhsLt64 : lhsVal < 2 ^ 64
  /-- `rhsVal < 2 ^ 64` -/
  rhsLt64 : rhsVal < 2 ^ 64
  /-- left low operand holds `lhsVal % 2 ^ 32` -/
  lhsLo : p.alo.eval fst₂.frame = BitVec.ofNat 32 (lhsVal % 2 ^ 32)
  /-- left high operand holds `lhsVal / 2 ^ 32` -/
  lhsHi : p.ahi.eval fst₂.frame = BitVec.ofNat 32 (lhsVal / 2 ^ 32)
  /-- right low operand holds `rhsVal % 2 ^ 32` -/
  rhsLo : p.blo.eval fst₂.frame = BitVec.ofNat 32 (rhsVal % 2 ^ 32)
  /-- right high operand holds `rhsVal / 2 ^ 32` -/
  rhsHi : p.bhi.eval fst₂.frame = BitVec.ofNat 32 (rhsVal / 2 ^ 32)

section

variable {c : InvStateCtx .w32} {lhs rhs : Atom} {ty : Scalar} {lhsVal rhsVal : Nat}
  {p : WideAtomPair}

/-- Evaluates two 64-bit `atomWide` operands sequentially into `WidePairEval`. -/
public theorem evalWidePair (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (ok : WideAtomPairOk c lhs rhs ty lhsVal rhsVal p) :
    ∃ fst₂, WidePairEval c ty lhsVal rhsVal p fst₂ := by
  have hwide : Width.w32.bytes < ty.bytes .w32 := by
    rcases ok.ty64 with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have g1 := simGrows_atomWide ok.low₁
  have g2 := simGrows_atomWide ok.low₂
  have ev1 := Atom.evalScalar_eval ok.eval₁
  have ev2 := Atom.evalScalar_eval ok.eval₂
  obtain ⟨fst₁, w₁⟩ :=
    atomWide_word_out (query := ⟨c, p.afterLhs, lhs, p.lhsCode, p.alo, p.ahi, ty, lhsVal⟩) inv
      ok.low₁ ev1 hwide
  have inv₁ := (w₁.fresh.inv inv).realloc (inv.allocated.grow g1)
  obtain ⟨fst₂, w₂⟩ :=
    atomWide_word_out (query :=
      ⟨⟨c.run, c.scope, p.afterLhs, c.state, fst₁⟩, p.afterRhs, rhs, p.rhsCode, p.blo, p.bhi, ty,
        rhsVal⟩)
      inv₁ ok.low₂ ev2 hwide
  have aloB₁ := atomWide_below inv ev1 ok.low₁
  have halo₂ : p.alo.eval fst₂.frame = BitVec.ofNat 32 (lhsVal % 2 ^ 32) :=
    (w₂.fresh.toFramePreserved.eval_eq fun m hm => by
          have := aloB₁ m (by simp [hm])
          simp only [Footprint.fresh]
          omega).trans
      w₁.lo
  have hahi₂ : p.ahi.eval fst₂.frame = BitVec.ofNat 32 (lhsVal / 2 ^ 32) :=
    (w₂.fresh.toFramePreserved.eval_eq fun m hm => by
          have := aloB₁ m (by simp [hm])
          simp only [Footprint.fresh]
          omega).trans
      w₁.hi
  have ltx := inv.atom_lt ev1
  have lty := inv.atom_lt ev2
  exact
    ⟨fst₂,
      { ty64 := ok.ty64, growsLhs := g1, growsRhs := g2
        reach := fun _ _ r => w₁.reach.seq (w₂.reach.seq r)
        reachPair := w₁.reach.seq w₂.reach
        fresh := w₁.fresh.trans (w₂.fresh.mono g1.slots)
        aloBelow := fun m hm => Nat.lt_of_lt_of_le (aloB₁ m (by simp [hm])) g2.slots
        ahiBelow := fun m hm => Nat.lt_of_lt_of_le (aloB₁ m (by simp [hm])) g2.slots
        bloBelow := fun m hm => atomWide_below inv₁ ev2 ok.low₂ m (by simp [hm])
        bhiBelow := fun m hm => atomWide_below inv₁ ev2 ok.low₂ m (by simp [hm])
        lhsLt64 := by rcases ok.ty64 with h | h <;> simpa [h, Scalar.size] using ltx
        rhsLt64 := by rcases ok.ty64 with h | h <;> simpa [h, Scalar.size] using lty
        lhsLo := halo₂, lhsHi := hahi₂
        rhsLo := by simpa [Width.w32] using w₂.lo
        rhsHi := by simpa [Width.w32] using w₂.hi }⟩

end

/-- Context for a `BinStart .w32` right after its leading tick. -/
private def BinStart.tickCtx (b : BinStart .w32) : InvStateCtx .w32 :=
  ⟨b.base.run, b.base.low.scope, b.base.low.before, b.base.state.tick,
    { b.base.flatState with cost := b.base.flatState.cost + 1 }⟩

section

variable {b : BinStart .w32} {p : WideAtomPair} {fst₂ : Flat.State 32}
  {allocBefore allocAfter : Alloc} {slot : Nat} {cmp : Flat.Stmt}

/-- `binWideCmpCode_reaches` produces a `BinWideCmpPost` bundle from `WidePairOut`. -/
private theorem wideCmp_post (ok : BinStartOk b)
    (opsOk : WidePairEval b.tickCtx b.ty b.lhsVal b.rhsVal p fst₂)
    (hLe : p.afterRhs.nextSlot ≤ allocBefore.nextSlot)
    (hCmp :
      binWideCmpCode b.op b.ty slot p.alo p.ahi p.blo p.bhi allocBefore = .ok (cmp, allocAfter)) :
    ∃ st', BinWideCmpPost b.base.run.flat allocBefore allocAfter cmp slot fst₂ b.val st' :=
  binWideCmpCode_reaches
    ⟨b.base.run.flat, _, _, _, b.op, b.ty, _, p.alo, p.ahi, p.blo, p.bhi, fst₂, b.lhsVal, b.rhsVal,
      b.val⟩
    ⟨hCmp, fun m hm => Nat.lt_of_lt_of_le (opsOk.aloBelow m hm) hLe, fun m hm =>
      Nat.lt_of_lt_of_le (opsOk.ahiBelow m hm) hLe, fun m hm =>
      Nat.lt_of_lt_of_le (opsOk.bloBelow m hm) hLe, fun m hm =>
      Nat.lt_of_lt_of_le (opsOk.bhiBelow m hm) hLe, opsOk.lhsLo, opsOk.lhsHi, opsOk.rhsLo,
      opsOk.rhsHi, opsOk.lhsLt64, opsOk.rhsLt64, ok.applied, opsOk.ty64⟩

/-- Wide comparison targeting `.slot t` directly computes the boolean result into `t`. -/
private theorem bin_wide_cmp_slot {t : Nat} (ok : BinStartOk b)
    (opsOk : WidePairEval b.tickCtx b.ty b.lhsVal b.rhsVal p fst₂)
    (hMeta : binResult b.op b.ty = .bool ∧ b.base.low.dest = .slot t)
    (rest :
      (do
            let cmp ← binWideCmpCode b.op b.ty t p.alo p.ahi p.blo p.bhi
            pure (seqs [.tick 1, p.lhsCode, p.rhsCode, cmp]))
          p.afterRhs =
        .ok (b.base.low.code, b.base.low.after)) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  obtain ⟨cmp, a', hCmpStep⟩ := simBind_ok rest
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 hCmpStep.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨st', cOut⟩ := wideCmp_post ok opsOk (Nat.le_refl _) hCmpStep.1
  have chkTy : b.base.chk.ty = some (.scalar .bool) := by
    rw [← hMeta.1]
    exact ok.chkTy
  rw [← lowCode]
  refine
    ok.before.stores chkTy opsOk.fresh
      ⟨opsOk.growsLhs.trans opsOk.growsRhs,
        grows_binWideCmpCode b.op b.ty t p.alo p.ahi p.blo p.bhi _ _ _ hCmpStep.1⟩
      (by simp) fun ready => ?_
  rw [cOut.valEq, hMeta.2]
  refine ⟨st', opsOk.reach cmp st' cOut.reach, st'.frame.slots t, ?_, ?_⟩
  · refine
      ⟨fun k hk => ?_, cOut.frame.dataAddr, cOut.frame.mem rfl, cOut.frame.world, by
        simpa using cOut.frame.cost⟩
    by_cases hkt : k = t
    · rw [hkt]
      simp only [Flat.Frame.set, ↓reduceIte]
    · simp only [Flat.Frame.set, hkt, ↓reduceIte, cOut.frame.slots k (by rintro (h | h) <;> omega)]
      rfl
  · simp [Holds, Ty.admits, wordOf, Scalar.word, Scalar.bytes, Scalar.size, Width.bytes, Width.w32,
      cOut.valLt, cOut.slotEq]

/-- The fresh boolean slot produced by `binWideCmpCode` satisfies `CopyReady` for a non-slot
destination. -/
private theorem wide_cmp_copyReady {b : BinStart .w32} {afterRhs : Alloc} {fst₂ : Flat.State 32}
    (ready :
      StoreReady b.base.run b.base.low.scope afterRhs b.base.state.tick fst₂ (.scalar .bool)
        b.base.low.dest) :
    ∀ {afterCmp : Alloc} {cmp : Flat.Stmt} {afterState : Flat.State 32},
      BinWideCmpPost b.base.run.flat { afterRhs with nextSlot := afterRhs.nextSlot + 1 } afterCmp
          cmp afterRhs.nextSlot fst₂ b.val afterState →
        OnlyFresh afterRhs fst₂ afterState ∧
          CopyReady (width := .w32) (homeIn b.base.run b.base.low.scope) afterRhs afterCmp
            afterState (.scalar .bool) (.scalar .bool (valNumber b.val))
            (.word (.slot afterRhs.nextSlot)) b.base.low.dest := by
  intro afterCmp cmp afterState cOut
  have fcmp : OnlyFresh afterRhs fst₂ afterState :=
    (cOut.frame.mono (fp₂ := Footprint.fresh afterRhs.nextSlot)
        ⟨fun k hk => by
          simp only [Footprint.slot, Footprint.fresh] at hk ⊢
          omega, id⟩
        rfl).toOnlyFresh
  have hS : afterRhs.nextSlot + 1 ≤ afterCmp.nextSlot := cOut.nextLe
  exact
    ⟨fcmp,
      { grows := Nat.le_trans (Nat.le_succ _) hS
        holds :=
          ⟨by simp [Ty.admits, Scalar.size, cOut.valLt], valNumber b.val, by
            simp [wordOf, Scalar.bytes, Width.bytes, Width.w32], by
            simp [Flat.Operand.eval, cOut.slotEq, Width.w32]⟩
        srcBelow := by
          simp only [srcSlots, List.mem_singleton, forall_eq]
          omega
        destBelow := fun k hk =>
          Nat.lt_of_lt_of_le (ready.dest.reads k hk) (Nat.le_trans (Nat.le_succ _) hS)
        fits := ready.dest.fits
        room := fun a o hd pos => by
          have aBelow := ready.dest.reads a (by simp [hd, destReads])
          rw [fcmp.slots a aBelow, fcmp.mem]
          exact DestOk.room (by simpa only [← hd] using ready) pos
        pairApart := ⟨nofun, nofun, nofun⟩
        memApart := nofun }⟩

/-- Wide comparison targeting a non-slot destination writes into a fresh slot and copies it. -/
private theorem bin_wide_cmp_copy (ok : BinStartOk b)
    (opsOk : WidePairEval b.tickCtx b.ty b.lhsVal b.rhsVal p fst₂)
    (chkTy : b.base.chk.ty = some (.scalar .bool))
    (rest :
      (do
            let t ← freshSlot
            let cmp ← binWideCmpCode b.op b.ty t p.alo p.ahi p.blo p.bhi
            let cp ← copy b.base.low.scope.width (.scalar .bool) (.word (.slot t)) b.base.low.dest
            pure (seqs [.tick 1, p.lhsCode, p.rhsCode, cmp, cp]))
          p.afterRhs =
        .ok (b.base.low.code, b.base.low.after)) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  obtain ⟨cmp, a₁, hCmpStep⟩ := simBind_ok (simFresh_bind_ok rest)
  obtain ⟨cp, a₂, hCpStep⟩ := simBind_ok hCmpStep.2
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 hCpStep.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨st', cOut⟩ :=
    wideCmp_post ok opsOk (allocBefore := { p.afterRhs with nextSlot := p.afterRhs.nextSlot + 1 })
      (Nat.le_succ _) hCmpStep.1
  have gCmp :=
    grows_binWideCmpCode b.op b.ty p.afterRhs.nextSlot p.alo p.ahi p.blo p.bhi _ _ _ hCmpStep.1
  have gCp :=
    grows_copy b.base.low.scope.width (.scalar .bool) (.word (.slot p.afterRhs.nextSlot))
      b.base.low.dest _ _ _ hCpStep.1
  rw [← lowCode]
  refine
    ok.before.storesCharged chkTy opsOk.fresh
      ⟨opsOk.growsLhs.trans opsOk.growsRhs, (Alloc.Grows.bump p.afterRhs 1).trans (gCmp.trans gCp)⟩
      (by simp) fun ready => ?_
  obtain ⟨fcmp, copyReady⟩ := wide_cmp_copyReady ready cOut
  obtain ⟨fst₃, charged, cCopy⟩ :=
    copy_stored_view
      ⟨b.base.run.flat, homeIn b.base.run b.base.low.scope, a₁, b.base.low.after, .scalar .bool,
        .scalar .bool (valNumber b.val), .word (.slot p.afterRhs.nextSlot), b.base.low.dest, cp,
        st'⟩
      copyReady (by simpa only [ok.before.inv.scopeWidth] using hCpStep.1)
  have wle : a₁.work + charged ≤ b.base.low.after.work := cCopy.workLe
  have gwCmp := gCmp.work
  have gw1 := opsOk.growsLhs.work
  have gw2 := opsOk.growsRhs.work
  rw [cOut.valEq]
  exact
    ⟨fst₃, charged, by omega, opsOk.reach (cmp.seq cp) _ (cOut.reach.seq cCopy.reach),
      Stored.prefix fcmp ready.dest.reads cCopy.stored⟩

/-- A wide comparison on a 32-bit target simulates across all destination kinds. -/
private theorem bin_sim_wide_cmp (ok : BinStartOk b)
    (opsOk : WidePairEval b.tickCtx b.ty b.lhsVal b.rhsVal p fst₂)
    (hRes : binResult b.op b.ty = .bool)
    (restCmp :
      (match b.base.low.dest with
          | .none => pure (seqs [.tick 1, p.lhsCode, p.rhsCode])
          | .slot t => do
            let cmp ← binWideCmpCode b.op b.ty t p.alo p.ahi p.blo p.bhi
            pure (seqs [.tick 1, p.lhsCode, p.rhsCode, cmp])
          | _ => do
            let t ← freshSlot
            let cmp ← binWideCmpCode b.op b.ty t p.alo p.ahi p.blo p.bhi
            let cp ← copy b.base.low.scope.width (.scalar .bool) (.word (.slot t)) b.base.low.dest
            pure (seqs [.tick 1, p.lhsCode, p.rhsCode, cmp, cp]))
          p.afterRhs =
        .ok (b.base.low.code, b.base.low.after)) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  have chkTy : b.base.chk.ty = some (.scalar .bool) := by
    rw [← hRes]
    exact ok.chkTy
  cases hdest : b.base.low.dest with
  | none =>
    simp only [hdest] at restCmp
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 restCmp
    simp only [seqs] at lowCode
    rw [← hdest, ← lowCode]
    refine
      ok.before.stores chkTy opsOk.fresh
        ⟨opsOk.growsLhs.trans opsOk.growsRhs, by
          rw [← hAfter]
          exact Alloc.Grows.refl _⟩
        (by simp) fun _ => by
        rw [hdest]
        exact ⟨fst₂, opsOk.reachPair, OnlyFresh.refl _ _⟩
  | slot t =>
    simp only [hdest] at restCmp
    rw [← hdest]
    exact bin_wide_cmp_slot ok opsOk ⟨hRes, hdest⟩ restCmp
  | wide _ _
  | pair _
  | mem _ _ =>
    simp only [hdest] at restCmp
    rw [← hdest] at restCmp ⊢
    exact bin_wide_cmp_copy ok opsOk chkTy restCmp

/-- Non-comparison 64-bit binary operations on 32-bit targets satisfy the `WideBuilderStep`
obligation. -/
private theorem bin_wide_makes (ok : BinStartOk b)
    (opsOk : WidePairEval b.tickCtx b.ty b.lhsVal b.rhsVal p fst₂)
    (notCmp : ¬(b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le)) :
    ∀ rlo rhi a₀ a₁ mc,
      p.afterRhs.nextSlot ≤ rlo →
        p.afterRhs.nextSlot ≤ rhi →
        rlo < a₀.nextSlot →
        rhi < a₀.nextSlot →
        rlo ≠ rhi →
        binWideCode b.op b.ty rlo rhi p.alo p.ahi p.blo p.bhi a₀ = .ok (mc, a₁) →
        ∃ (fst' : Flat.State 32) (charged : Nat),
          WideBuilderStep b.base.run.flat a₀ a₁ mc rlo rhi (valNumber b.val) fst₂ fst' charged := by
  intro rlo rhi a₀ a₁ mc hrlo_ge hrhi_ge hrlo_lt hrhi_lt hrNe hmc
  have hLe : p.afterRhs.nextSlot ≤ a₀.nextSlot := by omega
  have hNot : ∀ r, p.afterRhs.nextSlot ≤ r → NotInWideOps r p.alo p.ahi p.blo p.bhi := fun r hr =>
    ⟨fun h => Nat.not_lt_of_ge hr (opsOk.aloBelow r h), fun h =>
      Nat.not_lt_of_ge hr (opsOk.ahiBelow r h), fun h => Nat.not_lt_of_ge hr (opsOk.bloBelow r h),
      fun h => Nat.not_lt_of_ge hr (opsOk.bhiBelow r h)⟩
  obtain ⟨st', hOp⟩ :=
    binWideCode_reaches (c :=
      ⟨b.base.run.flat, a₀, a₁, mc, b.op, b.ty, rlo, rhi, p.alo, p.ahi, p.blo, p.bhi, fst₂,
        b.lhsVal, b.rhsVal, b.val⟩)
      ⟨opsOk.ty64, hmc,
        ⟨hrlo_lt, hrhi_lt, hrNe, fun m hm => Nat.lt_of_lt_of_le (opsOk.aloBelow m hm) hLe,
          fun m hm => Nat.lt_of_lt_of_le (opsOk.ahiBelow m hm) hLe, fun m hm =>
          Nat.lt_of_lt_of_le (opsOk.bloBelow m hm) hLe, fun m hm =>
          Nat.lt_of_lt_of_le (opsOk.bhiBelow m hm) hLe, hNot rlo hrlo_ge, hNot rhi hrhi_ge,
          opsOk.lhsLt64, opsOk.rhsLt64, opsOk.lhsLo, opsOk.lhsHi, opsOk.rhsLo, opsOk.rhsHi⟩,
        ok.applied⟩
      ⟨fun h => notCmp (.inl h), fun h => notCmp (.inr (.inl h)), fun h =>
        notCmp (.inr (.inr (.inl h))), fun h => notCmp (.inr (.inr (.inr h)))⟩
  have hCost : st'.cost = fst₂.cost + (a₁.work - a₀.work) := hOp.frame.cost
  have hWorkLe : a₀.work ≤ a₁.work := hOp.workLe
  exact
    ⟨{ st' with cost := fst₂.cost }, a₁.work - a₀.work, hOp.nextLe, by omega, by
      cases st'
      dsimp only at hCost ⊢
      subst hCost
      exact hOp.reach,
      ⟨hOp.frame.slots, hOp.frame.dataAddr, hOp.frame.mem, hOp.frame.world, by simp⟩, hOp.loVal,
      hOp.hiVal⟩

/-- A non-comparison 64-bit binary operation on a 32-bit target simulates via
`ScalarCommit.toWide`. -/
private theorem bin_sim_wide_arith (ok : BinStartOk b)
    (opsOk : WidePairEval b.tickCtx b.ty b.lhsVal b.rhsVal p fst₂)
    (notCmp : ¬(b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le))
    (rest :
      (do
            let code ←
              toDestWide b.base.low.scope.width (.scalar b.ty) b.base.low.dest fun rlo rhi =>
                  binWideCode b.op b.ty rlo rhi p.alo p.ahi p.blo p.bhi
            pure (seqs [.tick 1, p.lhsCode, p.rhsCode, code]))
          p.afterRhs =
        .ok (b.base.low.code, b.base.low.after)) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  have hRes : binResult b.op b.ty = b.ty := by
    cases hOp : b.op <;>
      first
      | rfl
      | exact absurd (by simp [hOp]) notCmp
  have chkTy : b.base.chk.ty = some (.scalar b.ty) := by
    rw [← hRes]
    exact ok.chkTy
  have vEq : b.val = .scalar b.ty (valNumber b.val) := by
    rw [← hRes]
    exact ok.valEq
  have vLt : valNumber b.val < b.ty.size .w32 := by
    rw [← hRes]
    exact ok.valLt
  obtain ⟨c3, m3, h3Step⟩ := simBind_ok rest
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h3Step.2
  subst hAfter
  simp only [seqs] at lowCode
  have hwide : Width.w32.bytes < b.ty.bytes .w32 := by
    rcases opsOk.ty64 with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  rw [← lowCode, vEq]
  exact
    ScalarCommit.toWide
      ⟨ok.before, chkTy, opsOk.fresh, opsOk.growsLhs.trans opsOk.growsRhs,
        grows_toDestWide (.scalar b.ty) b.base.low.dest
          (fun rlo rhi => binWideCode b.op b.ty rlo rhi p.alo p.ahi p.blo p.bhi)
          (fun rlo rhi => grows_binWideCode b.op b.ty rlo rhi p.alo p.ahi p.blo p.bhi) _ _ _
          h3Step.1,
        vLt, fun _ r => opsOk.reach c3 _ r⟩
      hwide h3Step.1 (bin_wide_makes ok opsOk notCmp)

end

/-- A word-sized binary operation simulates via `operands_reach` and `ScalarCommit.toNarrow`. -/
private theorem bin_sim_narrow {width : Width} {b : BinStart width} (ok : BinStartOk b)
    (hsmall : b.ty.bytes width ≤ width.bytes) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  have hlow := ok.before.lowered
  simp only [lowerExp_bin, Millipede.Lower.lowerBin, ok.before.inv.scopeWidth, Nat.not_lt.2 hsmall,
    ↓reduceIte] at hlow
  have hNarrow :
    (do
          let (c₁, a) ← atomOperand b.base.low.scope b.lhs
          let (c₂, bOp) ← atomOperand b.base.low.scope b.rhs
          let c₃ ←
            toDest width (.scalar (binResult b.op b.ty)) b.base.low.dest fun t =>
                binCode width b.op b.ty t a bOp
          pure (seqs [.tick 1, c₁, c₂, c₃]))
        b.base.low.before =
      .ok (b.base.low.code, b.base.low.after) := by
    cases hOp : b.op <;> simpa only [hOp, binResult] using hlow
  obtain ⟨r1, m₁, h1Step⟩ := simBind_ok hNarrow
  obtain ⟨r2, m₂, h2Step⟩ := simBind_ok h1Step.2
  obtain ⟨c₃, m₃, h3Step⟩ := simBind_ok h2Step.2
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h3Step.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨fst₂, ops⟩ :=
    operands_reach (c :=
      ⟨b.base.run, b.base.low.scope, b.base.low.before, b.base.state.tick,
        { b.base.flatState with cost := b.base.flatState.cost + 1 }⟩)
      ok.before.inv.tick (q :=
      ⟨m₁, m₂, b.ty, b.lhs, b.rhs, r1.1, r2.1, r1.2, r2.2, b.lhsVal, b.rhsVal⟩)
      ⟨h1Step.1, h2Step.1, ok.lhsEval, ok.rhsEval⟩
  rw [← lowCode, ok.valEq]
  exact
    ScalarCommit.toNarrow
      ⟨ok.before, ok.chkTy, ops.operands.fresh,
        (simGrows_atomOperand h1Step.1).trans (simGrows_atomOperand h2Step.1),
        grows_toDest width (.scalar (binResult b.op b.ty)) b.base.low.dest _ m₂ c₃ b.base.low.after
          h3Step.1,
        ok.valLt, fun _ r => ops.seqCont c₃ _ r⟩
      (by
        rcases width.valid with hw | hw <;> cases b.op <;>
          simp [binResult, Scalar.bytes, Width.bytes, hw] <;>
          simpa [Scalar.bytes, Width.bytes, hw] using hsmall)
      (by simpa only [ok.before.inv.scopeWidth] using h3Step.1) fun t =>
      ⟨3, by
        have hExec := exec_binCode ⟨b.base.run.flat, 0, fst₂⟩ ⟨b.op, b.ty, t, r1.2, r2.2⟩
        rw [ops.operands.first, ops.operands.second,
          binWord_correct ⟨b.op, b.ty, b.lhsVal, b.rhsVal, b.val⟩ hsmall ⟨ok.lhsLt, ok.rhsLt⟩
            ok.applied] at hExec
        exact hExec⟩

/-- A 64-bit binary operation on a 32-bit target simulates by dispatching to comparison or
arithmetic lowering. -/
private theorem bin_sim_wide {b : BinStart .w32} (ok : BinStartOk b)
    (hty64 : b.ty = .u64 ∨ b.ty = .i64) (hwide : Width.w32.bytes < b.ty.bytes .w32) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  have hlow := ok.before.lowered
  rw [lowerExp_bin] at hlow
  delta Millipede.Lower.lowerBin at hlow
  have hwideS : b.base.low.scope.width.bytes < b.ty.bytes b.base.low.scope.width := by
    rw [ok.before.inv.scopeWidth]
    exact hwide
  simp only [hwideS, ↓reduceIte] at hlow
  obtain ⟨r1, m1, h1Step⟩ := simBind_ok hlow
  obtain ⟨c1, alo, ahi⟩ := r1
  obtain ⟨r2, m2, h2Step⟩ := simBind_ok h1Step.2
  obtain ⟨c2, blo, bhi⟩ := r2
  let p : WideAtomPair := ⟨c1, alo, ahi, m1, c2, blo, bhi, m2⟩
  obtain ⟨fst₂, opsOk⟩ :=
    evalWidePair (c := b.tickCtx) (p := p) ok.before.inv.tick
      ⟨h1Step.1, h2Step.1, ok.lhsEval, ok.rhsEval, hty64⟩
  by_cases hcmp : b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le
  · have hRes : binResult b.op b.ty = .bool := by rcases hcmp with h | h | h | h <;> rw [h] <;> rfl
    have hRest := h2Step.2
    exact
      bin_sim_wide_cmp ok opsOk hRes
        (by rcases hcmp with h | h | h | h <;> simp only [h] at hRest ⊢ <;> exact hRest)
  · have hRest := h2Step.2
    exact
      bin_sim_wide_arith ok opsOk hcmp
        (by
          cases hOp : b.op <;> simp only [hOp] at hcmp hRest ⊢ <;>
            first
            | exact hRest
            | exact absurd (by decide) hcmp)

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

/-- A binary operation simulates by computing the Core result and storing it via `toDest`. -/
public theorem bin_sim (width : Width) (op : Core.BinOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.bin op ty lhs rhs) := by
  intro run low chk st fst out before eval
  have chkTy := bin_sim_chkTy (ctx := ⟨run, low, chk, st, fst⟩) before
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  obtain ⟨x, y, hBoth⟩ := evalScalar_both ⟨width, ty, st.cells, lhs, rhs⟩ eval
  obtain ⟨val, applied, rfl⟩ := Option.map_eq_some_iff.1 hBoth.applied
  have inv := before.inv.tick
  have ltx := inv.atom_lt (Atom.evalScalar_eval hBoth.lhs)
  have lty := inv.atom_lt (Atom.evalScalar_eval hBoth.rhs)
  obtain ⟨vEq, vLt⟩ := BinOp.apply_fits applied ltx lty
  let b : BinStart width := ⟨⟨run, low, chk, st, fst⟩, op, ty, lhs, rhs, x, y, val⟩
  have ok : BinStartOk b := ⟨before, chkTy, hBoth.lhs, hBoth.rhs, applied, ltx, lty, vEq, vLt⟩
  by_cases hwide : width.bytes < ty.bytes width
  · have ⟨hw32, hty64⟩ := width_w32_of_wide hwide
    subst hw32
    exact bin_sim_wide ok hty64 hwide
  · exact bin_sim_narrow ok (Nat.le_of_not_lt hwide)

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

/-- Wrapping conversion `unMake` expands to `convWNarrow` for any source scalar type. -/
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

/-- Destination slot, operator, and operands of a Flat binary instruction. This is data. -/
public structure FlatBinOp where
  /-- destination slot -/
  dst : Nat
  /-- Flat binary operator -/
  op : Flat.BinOp
  /-- left operand -/
  lhs : Flat.Operand
  /-- right operand -/
  rhs : Flat.Operand

/-- A binary instruction whose operation gives the word `v` sets its destination to `v`. -/
public theorem Reaches.bin_to {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w} (instr : FlatBinOp)
    {v : Word w} (h : instr.op.eval (instr.lhs.eval st.frame) (instr.rhs.eval st.frame) = v) :
    Reaches ctx (.bin instr.dst instr.op instr.lhs instr.rhs) st
      { st with frame := st.frame.set instr.dst v } := by
  rw [← h]
  exact Reaches.bin st instr.dst instr.op instr.lhs instr.rhs

/-- Converting a narrow scalar to a 64-bit scalar on 32-bit targets sign-extends `i32` and
zero-extends every other narrow scalar. -/
private theorem un_narrow_to_wide_val {ty target : Scalar} {x : Nat}
    (hTarget : target = .u64 ∨ target = .i64) (hSrc : ty ≠ .u64 ∧ ty ≠ .i64)
    (hx : x < ty.size .w32) :
    let n := Scalar.ofInt .w32 target (Scalar.toInt .w32 ty x)
    n < target.size .w32 ∧
      ((ty = .i32 ∧ (x < 2 ^ 31 ∧ n = x ∨ 2 ^ 31 ≤ x ∧ n = 2 ^ 64 - 2 ^ 32 + x)) ∨
        (ty ≠ .i32 ∧ n = x ∧ x < 2 ^ 32)) := by
  have hx32 : x < 2 ^ 32 := by cases ty <;> simp_all [Scalar.size, Width.w32] <;> omega
  rcases hTarget with hT | hT <;> cases hTy : ty <;> (try simp [hTy] at hSrc)
  case inl.i32 | inr.i32 =>
    simp only [hTy, Scalar.size] at hx
    by_cases hlt : x < 2 ^ 31
    · have hEq : Scalar.ofInt .w32 target (Scalar.toInt .w32 .i32 x) = x := by
        rw [hT]
        simp [Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed, show ¬2 ^ 32 ≤ 2 * x by omega]
        omega
      exact
        ⟨by
          rw [hEq, hT]
          simp [Scalar.size]
          omega, .inl ⟨rfl, .inl ⟨hlt, hEq⟩⟩⟩
    · have hEq : Scalar.ofInt .w32 target (Scalar.toInt .w32 .i32 x) = 2 ^ 64 - 2 ^ 32 + x := by
        rw [hT]
        simp only [Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
          show 2 ^ 32 ≤ 2 * x by omega, decide_true, Bool.true_and, ↓reduceIte]
        omega
      exact
        ⟨by
          rw [hEq, hT]
          simp [Scalar.size]
          omega, .inl ⟨rfl, .inr ⟨by omega, hEq⟩⟩⟩
  all_goals
    have hEq : Scalar.ofInt .w32 target (Scalar.toInt .w32 ty x) = x := by
      rw [hT]
      simp only [hTy, Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      first
      | ( rw [Int.emod_eq_of_lt (by omega) (by omega)]
          rfl)
      | ( simp
          omega)
    exact
      ⟨by
        rw [hTy] at hEq
        rw [hEq, hT]
        simp [Scalar.size]
        omega, .inr ⟨by decide, by simpa [hTy] using hEq, hx32⟩⟩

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

/-- Proof obligations for a word-sized unary operation. This is proof-only evidence. -/
private structure UnReachesReady {width : Width} (fst : Flat.State width.bits) (opd : Flat.Operand)
    (inputVal : Nat) (val : Val) (op : Core.UnOp) (ty : Scalar) : Prop where
  /-- the input scalar fits in one machine word -/
  inSmall : ty.bytes width ≤ width.bytes
  /-- the result scalar fits in one machine word -/
  outSmall : (unResult op ty).bytes width ≤ width.bytes
  /-- the operand holds the input scalar's word -/
  opWord : opd.eval fst.frame = BitVec.ofNat width.bits (ty.word width inputVal)
  /-- the input value fits in `ty` -/
  xLt : inputVal < ty.size width
  /-- Core's unary operator yields `val` -/
  applied : op.apply width ty inputVal = some val

/-- Statement proved by `un_reaches` and its helpers. -/
private def UnReachesGoal {width : Width} (ctx : Flat.Ctx width.bits) (fst : Flat.State width.bits)
    (opd : Flat.Operand) (val : Val) (op : Core.UnOp) (ty : Scalar) : Prop :=
  val = .scalar (unResult op ty) (valNumber val) ∧
    valNumber val < (unResult op ty).size width ∧
    ∀ t,
      Reaches ctx (unMake width op ty opd t) fst
        { fst with
          frame :=
            fst.frame.set t
              (BitVec.ofNat width.bits ((unResult op ty).word width (valNumber val))) }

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
        · exact Or.inr ⟨rfl, by omega, by omega⟩)

section

variable {width : Width} {ctx : Flat.Ctx width.bits} {fst : Flat.State width.bits}
  {opd : Flat.Operand} {inputVal : Nat} {val : Val} {op : Core.UnOp} {ty target : Scalar}

/-- Narrow `.conv` at any valid target width preserves the machine word via `.mov`. -/
private theorem un_reaches_conv
    (ready : UnReachesReady (width := width) fst opd inputVal val (.conv target) ty) :
    UnReachesGoal (width := width) ctx fst opd val (.conv target) ty := by
  obtain ⟨y, cw⟩ := Core.UnOp.conv_word ready.applied ready.xLt
  have hWordEq : target.word width y = ty.word width inputVal := by
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl
    · have inS := ready.inSmall
      have outS := ready.outSmall
      have hx := ready.xLt
      have hy := cw.lt
      have hx32 : inputVal < 2 ^ 32 := by
        cases ty <;> simp_all [Scalar.bytes, Width.bytes, Scalar.size] <;> omega
      have hy32 : y < 2 ^ 32 := by
        cases target <;> simp_all [unResult, Scalar.bytes, Width.bytes, Scalar.size] <;> omega
      have wy := cw.word
      have hyx : y = inputVal := by
        rcases word_w64_of_lt32 target y hy32 with h1 | ⟨rfl, _, h1b⟩ <;>
          rcases word_w64_of_lt32 ty inputVal hx32 with h2 | ⟨rfl, _, h2b⟩ <;>
          omega
      simp only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq, hyx]
    · exact cw.word
  refine
    ⟨by simp [unResult, cw.eq, valNumber], by simpa [unResult, cw.eq, valNumber] using cw.lt,
      fun t => ?_⟩
  simp only [unMake, unResult, cw.eq, valNumber, hWordEq]
  rw [← ready.opWord]
  exact Reaches.mov _ t opd

/-- Word-sized `not`, `toU8`, `toU8W`, `toUsize`, and `toU64` when the input scalar word equals its
raw value (`ty.word width inputVal = inputVal`). -/
private theorem un_reaches_basic
    (ready : UnReachesReady (width := width) fst opd inputVal val op ty)
    (hNoConv : (∀ t, op ≠ .conv t) ∧ (∀ t, op ≠ .convW t)) (hNotI32 : width.bits = 64 → ty ≠ .i32) :
    UnReachesGoal (width := width) ctx fst opd val op ty := by
  have inSmall := ready.inSmall
  have outSmall := ready.outSmall
  have hx := ready.xLt
  have h := ready.applied
  have ha : opd.eval fst.frame = BitVec.ofNat width.bits inputVal := by
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl
    · simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
    · have hne := hNotI32 rfl
      cases ty <;>
        first
        | exact absurd rfl hne
        | simpa [Scalar.word] using ready.opWord
  have eBool :
    inputVal < 2 →
      BitVec.ofNat width.bits inputVal ^^^ BitVec.ofNat width.bits 1 =
        BitVec.ofNat width.bits (1 - inputVal) :=
    fun lt => by rcases (show inputVal = 0 ∨ inputVal = 1 by omega) with h0 | h0 <;> simp [h0]
  cases op with
  | conv t => exact absurd rfl (hNoConv.1 t)
  | convW t => exact absurd rfl (hNoConv.2 t)
  | not
  | toU64
  | toU8
  | toU8W
  | toUsize =>
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl <;> cases ty
    all_goals try exact absurd rfl (hNotI32 rfl)
    all_goals try simp [unResult, Scalar.bytes, Width.bytes] at inSmall outSmall
    all_goals simp only [Core.UnOp.apply, reduceCtorEq] at h
    all_goals try split at h
    all_goals try simp only [reduceCtorEq] at h
    all_goals
      have hvEq : val = _ := (Option.some.inj h).symm
      refine
        ⟨by simp [hvEq, unResult, valNumber], by
          simp only [hvEq, unResult, valNumber, Scalar.size] at hx ⊢
          try simp only [Width.max] at *
          omega, fun t => by
          simp only [hvEq, unResult, valNumber, unMake]
          try simp only [show ∀ s n, Scalar.word ⟨32, .inl rfl⟩ s n = n from word_w32_eq]
          try simp only [Scalar.word]
          simp only [Scalar.size] at hx
          first
          | ( rw [← ha]
              exact Reaches.mov _ t opd)
          |
            exact
              Reaches.bin_to ⟨t, _, _, _⟩
                (by
                  simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
                  first
                  | exact xor_mask (k := 64) (by decide) hx
                  | exact xor_mask (k := 32) (by decide) hx
                  | exact xor_mask (k := 8) (by decide) hx
                  | exact eBool hx
                  | ( refine mask_ofNat inputVal 8 ?_
                      decide))⟩

end

section

variable {ctx32 : Flat.Ctx 32} {fst32 : Flat.State 32} {ctx64 : Flat.Ctx 64} {fst64 : Flat.State 64}
  {opd : Flat.Operand} {inputVal : Nat} {val : Val} {op : Core.UnOp} {ty target : Scalar}

/-- A successful wrapping conversion requires `target.hasWrap = true`. -/
private theorem convW_hasWrap {width : Width} {target ty : Scalar} {x : Nat} {val : Val}
    (h : Core.UnOp.apply width (.convW target) ty x = some val) : target.hasWrap = true := by
  simp only [Core.UnOp.apply, Bool.and_eq_true] at h
  split at h <;>
    first
    | exact ‹_ ∧ _›.2
    | cases h

/-- Narrow `.convW` on 32-bit targets masks to 8 bits for `u8` and moves directly for 32-bit
targets. -/
private theorem un_reaches_w32_convW
    (ready : UnReachesReady (width := ⟨32, .inl rfl⟩) fst32 opd inputVal val (.convW target) ty) :
    UnReachesGoal (width := ⟨32, .inl rfl⟩) ctx32 fst32 opd val (.convW target) ty := by
  have inSmall := ready.inSmall
  have outSmall := ready.outSmall
  have hx := ready.xLt
  have wl : inputVal < 2 ^ 32 := by
    cases ty <;> simp_all [Scalar.bytes, Width.bytes, Scalar.size] <;> omega
  have ht := convW_hasWrap ready.applied
  have hvEq := Core.UnOp.convW_number ready.applied
  have hmod32 : Scalar.word .w64 ty inputVal % 2 ^ 32 = inputVal := by
    rw [word_w64_mod32, Nat.mod_eq_of_lt wl]
  have ha' : opd.eval fst32.frame = BitVec.ofNat 32 inputVal := by
    simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
  cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
    try (simp [unResult, Scalar.bytes, Width.bytes] at outSmall)
  · refine
      ⟨by simp [hvEq, unResult, valNumber], by
        simp only [hvEq, unResult, valNumber, Scalar.size]
        exact Nat.mod_lt _ (by decide), fun t => ?_⟩
    simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 1 < 4 by decide, ↓reduceIte, Bool.false_eq_true,
      show ∀ n, Scalar.word ⟨32, .inl rfl⟩ .u8 n = n from fun _ => rfl]
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
    simp only [Operand.eval_imm, ha', Flat.BinOp.eval]
    rw [← Nat.mod_mod_of_dvd (Scalar.word Width.w64 ty inputVal) (by decide : 2 ^ 8 ∣ 2 ^ 32),
      hmod32]
    exact mask_ofNat (w := 32) inputVal 8 (by decide)
  all_goals
    refine
      ⟨by simp [hvEq, unResult, valNumber], by
        simp [hvEq, unResult, valNumber, Scalar.size, hmod32, wl], fun t => ?_⟩
    simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      hmod32, show ¬4 < 4 by decide, ↓reduceIte,
      show ∀ s n, Scalar.word ⟨32, .inl rfl⟩ s n = n from word_w32_eq]
    rw [← ha']
    exact Reaches.mov _ t opd

/-- Wrapping conversions `.convW` on 64-bit targets satisfy `UnReachesGoal`. -/
private theorem un_reaches_w64_convW
    (ready : UnReachesReady (width := ⟨64, .inr rfl⟩) fst64 opd inputVal val (.convW target) ty) :
    UnReachesGoal (width := ⟨64, .inr rfl⟩) ctx64 fst64 opd val (.convW target) ty := by
  have ha : opd.eval fst64.frame = BitVec.ofNat 64 (ty.word .w64 inputVal) := ready.opWord
  have wl : ty.word .w64 inputVal < 2 ^ 64 := Scalar.word_lt ready.xLt
  have ht := convW_hasWrap ready.applied
  have hvEq := Core.UnOp.convW_number ready.applied
  cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
    refine
      ⟨by simp [hvEq, unResult, valNumber], by
        simp [hvEq, unResult, valNumber, Scalar.size]
        exact Nat.mod_lt _ (by decide), fun t => ?_⟩
  case u64 |
    i64 =>
    simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      show ¬8 < 8 by decide, ↓reduceIte, Nat.mod_eq_of_lt wl]
    rw [Scalar.word_of_ne _ (by decide), ← ha]
    exact Reaches.mov _ t opd
  case u8 |
    u32 =>
    simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 1 < 8 by decide, show 4 < 8 by decide, ↓reduceIte, Bool.false_eq_true]
    rw [Scalar.word_of_ne _ (by decide)]
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
    simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
    first
    | exact mask_ofNat (w := 64) _ 8 (by omega)
    | exact mask_ofNat (w := 64) _ 32 (by omega)
  case
    i32 =>
    simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 4 < 8 by decide, ↓reduceIte]
    refine (Reaches.mov (ctx := ctx64) fst64 t opd).seq ⟨2, ?_⟩
    have mod32 : ty.word .w64 inputVal % 2 ^ 32 = inputVal % 2 ^ 32 := word_w64_mod32 ty inputVal
    rw [exec_canonOf_word (width := ⟨64, .inr rfl⟩) ⟨ctx64, 0, _⟩ .i32 t (n := inputVal % 2 ^ 32)
        (by simp [ha, Scalar.bytes, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), mod32])]
    simp [Frame.set_set, mod32]

/-- Unary operations other than `conv` and `convW` on `i32` for 64-bit targets satisfy
`UnReachesGoal`. -/
private theorem un_reaches_w64_i32
    (ready : UnReachesReady (width := ⟨64, .inr rfl⟩) fst64 opd inputVal val op .i32)
    (hNotConv : (∀ t, op ≠ .conv t) ∧ (∀ t, op ≠ .convW t)) :
    UnReachesGoal (width := ⟨64, .inr rfl⟩) ctx64 fst64 opd val op .i32 := by
  have ha : opd.eval fst64.frame = BitVec.ofNat 64 (Scalar.word .w64 .i32 inputVal) := ready.opWord
  have hx : inputVal < 2 ^ 32 := ready.xLt
  have h := ready.applied
  cases op with
  | conv t => exact absurd rfl (hNotConv.1 t)
  | convW t => exact absurd rfl (hNotConv.2 t)
  | not
  | toU64
  | toUsize
  | toU8W
  | toU8 =>
    simp only [Core.UnOp.apply] at h
    (try split at h) <;> (try simp only [reduceCtorEq] at h)
    have hvEq : val = _ := (Option.some.inj h).symm
    refine
      ⟨by simp [hvEq, unResult, valNumber], by
        simp [hvEq, valNumber, unResult, Scalar.size]
        omega, fun t => ?_⟩
    simp only [hvEq, unMake, unResult, valNumber, ↓reduceIte]
    first
    |
      exact
        Reaches.bin_to ⟨t, _, _, _⟩
          (by
            simpa only [Operand.eval_imm, ha, Flat.BinOp.eval, Scalar.size,
              show (⟨64, .inr rfl⟩ : Width) = .w64 from rfl] using not_i32 hx)
    |
      exact
        Reaches.bin_to ⟨t, _, _, _⟩
          (by
            simp only [Operand.eval_imm, ha, Flat.BinOp.eval, Scalar.word, u32Mask,
              show Width.w64.bits = 64 from rfl]
            first
            | rw [mask_ofNat (w := 64) _ 32 (by omega)]
            | rw [mask_ofNat (w := 64) _ 8 (by omega)]
            congr 1
            split <;> omega)
    |
      simpa [ha, Scalar.word, show inputVal < 2 ^ 31 by omega] using
        Reaches.mov (ctx := ctx64) fst64 t opd

end

section

variable {width : Width} {ctx : Flat.Ctx width.bits} {fst : Flat.State width.bits}
  {opd : Flat.Operand} {inputVal : Nat} {val : Val} {op : Core.UnOp} {ty : Scalar}

/-- A unary operation of its type gives a scalar of its result type, whose word its code computes
from the operand's word. -/
private theorem un_reaches (ready : UnReachesReady (width := width) fst opd inputVal val op ty) :
    UnReachesGoal (width := width) ctx fst opd val op ty := by
  cases op with
  | conv target => exact un_reaches_conv ready
  | convW target =>
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl
    · exact un_reaches_w32_convW ready
    · exact un_reaches_w64_convW ready
  | not
  | toU64
  | toU8
  | toU8W
  | toUsize =>
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl
    · exact un_reaches_basic ready ⟨fun _ => nofun, fun _ => nofun⟩ (fun h => by cases h)
    · cases ty with
      | i32 => exact un_reaches_w64_i32 ready ⟨fun _ => nofun, fun _ => nofun⟩
      | u8
      | u32
      | u64
      | i64
      | usize
      | bool => exact un_reaches_basic ready ⟨fun _ => nofun, fun _ => nofun⟩ (fun _ => by decide)

end

/-- Checked type of a unary operation matches `unResult op ty`. -/
private theorem un_sim_chkTy {width : Width} {ctx : ExpSimCtx width} {op : Core.UnOp} {ty : Scalar}
    {arg : Atom} (before : Before ctx.run ctx.low ctx.chk (.un op ty arg) ctx.state ctx.flatState) :
    ctx.chk.ty = some (.scalar (unResult op ty)) := by
  have hTyped := before.typed
  simp only [Check.typeOf] at hTyped
  obtain ⟨_, _, hAfterArg⟩ := simExBind_ok hTyped
  obtain ⟨t, typed, eqPure⟩ := simExBind_ok hAfterArg
  have eq : some t = ctx.chk.ty := Except.ok.inj eqPure
  cases op <;> cases ty <;> simp only [Check.unTy] at typed <;> (try split at typed) <;>
    simp only [Except.ok.injEq, reduceCtorEq] at typed <;>
    cases typed <;>
    simp only [unResult, ← eq]

/-- Shared inputs for simulating a unary operation at any target width. This is data. -/
private structure UnSimCtx (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- the Core unary operator -/
  op : Core.UnOp
  /-- the input scalar type -/
  ty : Scalar
  /-- the operand atom -/
  arg : Atom
  /-- the input scalar's natural value -/
  inputVal : Nat
  /-- the Core result value -/
  val : Val

/-- Shared proof obligations for simulating a unary operation. This is proof-only evidence. -/
private structure UnSimReady {width : Width} (u : UnSimCtx width) : Prop where
  /-- pre-state invariant for the unary operation -/
  before :
    Before u.base.run u.base.low u.base.chk (.un u.op u.ty u.arg) u.base.state u.base.flatState
  /-- checked type equals `unResult u.op u.ty` -/
  chkTy : u.base.chk.ty = some (.scalar (unResult u.op u.ty))
  /-- operand atom evaluates to `.scalar u.ty u.inputVal` -/
  argEval : u.arg.eval width u.base.state.cells = some (.scalar u.ty u.inputVal)
  /-- `u.inputVal` fits in `u.ty` -/
  argLt : u.inputVal < u.ty.size width
  /-- Core's unary operator yields `u.val` -/
  applied : u.op.apply width u.ty u.inputVal = some u.val

/-- Builder passed to `toDestWide` for a wide-to-wide unary operation. -/
private def unWwBuilder (op : Core.UnOp) (alo ahi : Flat.Operand) (rlo rhi : Nat) : M Flat.Stmt :=
  match op with
  | .not => pure (seqs [.bin rlo .bxor alo (.imm u32Mask), .bin rhi .bxor ahi (.imm u32Mask)])
  | _ => pure (seqs [.mov rlo alo, .mov rhi ahi])

/-- Named outcome of per-operator wide unary case analysis. This is proof-only evidence. -/
private structure WideUnCaseOut (u : UnSimCtx .w32) (mid : Alloc)
    (builder : Nat → Nat → M Flat.Stmt) (fst₁ : Flat.State 32) (n : Nat) : Prop where
  /-- Core result equals `.scalar (unResult u.op u.ty) n` -/
  valEq : u.val = .scalar (unResult u.op u.ty) n
  /-- `n` fits in `unResult u.op u.ty` -/
  nLt : n < (unResult u.op u.ty).size .w32
  /-- the builder satisfies `WideBuilderStep` for any fresh `(rlo, rhi)` -/
  makes :
    ∀ rlo rhi (a₀ a₁ : Alloc) mc,
      mid.nextSlot ≤ rlo →
        mid.nextSlot ≤ rhi →
        rlo < a₀.nextSlot →
        rhi < a₀.nextSlot →
        rlo ≠ rhi →
        builder rlo rhi a₀ = .ok (mc, a₁) →
        ∃ fst' charged, WideBuilderStep u.base.run.flat a₀ a₁ mc rlo rhi n fst₁ fst' charged

/-- Non-complement wide-to-wide unary operations preserve `u.inputVal`. -/
private theorem un_ww_id_val {u : UnSimCtx .w32} (ready : UnSimReady u)
    (hty64 : u.ty = .u64 ∨ u.ty = .i64)
    (hout64 : unResult u.op u.ty = .u64 ∨ unResult u.op u.ty = .i64) (hNotNot : u.op ≠ .not) :
    u.val = .scalar (unResult u.op u.ty) u.inputVal ∧
      u.inputVal < (unResult u.op u.ty).size .w32 := by
  have lx64 : u.inputVal < 2 ^ 64 := by
    have lx := ready.argLt
    rcases hty64 with h | h <;> simpa [h, Scalar.size] using lx
  have applied := ready.applied
  cases hOp : u.op with
  | not => exact absurd hOp hNotNot
  | toU8
  | toU8W
  | toUsize =>
    rw [hOp] at hout64
    rcases hout64 with h | h <;> simp [unResult] at h
  | toU64 =>
    rw [hOp] at applied
    rcases hty64 with h | h <;>
      · rw [h] at applied
        simp only [Core.UnOp.apply, Option.some.injEq] at applied
        exact ⟨by simpa [unResult] using applied.symm, by simp [unResult, Scalar.size, lx64]⟩
  | conv target =>
    rw [hOp] at applied hout64
    simp only [unResult] at hout64
    obtain ⟨y, cw⟩ := Core.UnOp.conv_word applied ready.argLt
    have hyx : y = u.inputVal := by
      have wy := cw.word
      rcases hty64 with h | h <;> rcases hout64 with ht | ht <;>
        ( rw [h, ht] at wy
          simpa [Scalar.word] using wy)
    subst hyx
    exact ⟨by simpa [hOp, unResult] using cw.eq, by simpa [hOp, unResult] using cw.lt⟩
  | convW target =>
    rw [hOp] at applied hout64
    simp only [unResult] at hout64
    rcases hty64 with h | h <;> rcases hout64 with ht | ht <;>
      · rw [h, ht] at applied
        simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, ↓reduceIte, Scalar.toInt,
          Scalar.size, Scalar.ofInt, Scalar.signed, Option.some.injEq] at applied
        refine
          ⟨by
            simp only [unResult, ht, ← applied]
            congr 1
            (try split) <;> omega, by simp [unResult, ht, Scalar.size, lx64]⟩

section

variable {ctx : Flat.Ctx 32} {u : UnSimCtx .w32} {mid : Alloc} {wideCode : Flat.Stmt}
  {alo ahi : Flat.Operand} {fst₁ : Flat.State 32} {rlo rhi n : Nat} {a₀ a₁ : Alloc}
  {mc s1 s2 : Flat.Stmt}

/-- Lifts a pure two-instruction `seqs [s1, s2]` builder writing `(rlo, rhi)` into
`WideBuilderStep`. -/
private theorem wideBuilder_pure2 (hmc : (pure (seqs [s1, s2]) : M Flat.Stmt) a₀ = .ok (mc, a₁))
    (hPure : isPure (seqs [s1, s2]) = true ∧ ∀ d ∈ pureWrites (seqs [s1, s2]), d = rlo ∨ d = rhi)
    (hLo : (runPure fst₁.frame (seqs [s1, s2])).slots rlo = BitVec.ofNat 32 (n % 2 ^ 32))
    (hHi : (runPure fst₁.frame (seqs [s1, s2])).slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) :
    ∃ fst' charged, WideBuilderStep (width := .w32) ctx a₀ a₁ mc rlo rhi n fst₁ fst' charged := by
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmc
  exact
    ⟨_, 0, Nat.le_refl _, Nat.le_refl _, Reaches.of_isPure hPure.1,
      FramePreserved.of_isPure hPure.1 fun d hd => by
        have := hPure.2 d hd
        simp only [Footprint.pair]
        omega,
      hLo, hHi⟩

/-- Case analysis for wide-to-wide unary operations on 32-bit targets. -/
private theorem un_ww_opCase (ready : UnSimReady u) (hIn : Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32)
    (hAtom :
      atomWide u.base.low.scope u.arg u.base.low.before = .ok ((wideCode, alo, ahi), mid) ∧
        WideEvalOut u.base.run u.base.low.before wideCode alo ahi u.inputVal
          { u.base.flatState with cost := u.base.flatState.cost + 1 } fst₁) :
    ∃ n, WideUnCaseOut u mid (unWwBuilder u.op alo ahi) fst₁ n := by
  have hty64 := (width_w32_of_wide hIn).2
  have hout64 := (width_w32_of_wide hOut).2
  have lx64 : u.inputVal < 2 ^ 64 := by
    have lx := ready.argLt
    rcases hty64 with h | h <;> simpa [h, Scalar.size] using lx
  have hAhiBelow : ∀ m ∈ operandSlots ahi, m < mid.nextSlot := fun m hm =>
    atomWide_below ready.before.inv.tick ready.argEval hAtom.1 m (by simp [hm])
  by_cases hNot : u.op = .not
  · have applied := ready.applied
    rw [hNot] at applied
    have hv :
      u.val = .scalar (unResult .not u.ty) (2 ^ 64 - 1 - u.inputVal) ∧
        2 ^ 64 - 1 - u.inputVal < (unResult .not u.ty).size .w32 := by
      have lx := ready.argLt
      rcases hty64 with h | h <;>
        · rw [h] at applied lx
          simp only [Core.UnOp.apply, Option.some.injEq] at applied
          simp only [h, unResult, Scalar.size] at lx ⊢
          exact ⟨applied.symm, by omega⟩
    refine
      ⟨2 ^ 64 - 1 - u.inputVal, by simpa [hNot] using hv.1, by simpa [hNot] using hv.2,
        fun rlo rhi a₀ a₁ mc hrlo _ _ _ hrNe hmc =>
        wideBuilder_pure2 (by simpa [hNot, unWwBuilder] using hmc)
          ⟨rfl, fun d hd => by
            simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
            omega⟩
          ?_ ?_⟩
    all_goals
      dsimp only [runPure, seqs]
      simp only [Frame.set_slots, hrNe, ↓reduceIte, Flat.BinOp.eval, Operand.eval_imm,
        operand_eval_set_ge hAhiBelow hrlo, hAtom.2.lo, hAtom.2.hi]
      rw [show (u32Mask : Nat) = 2 ^ 32 - 1 from rfl,
        xor_mask (w := 32) (k := 32) (by omega)
          (by
            first
            | exact Nat.mod_lt _ (by decide)
            | omega)]
      congr 1
      omega
  · exact
      ⟨u.inputVal, by simpa [hNot] using (un_ww_id_val ready hty64 hout64 hNot).1, by
        simpa [hNot] using (un_ww_id_val ready hty64 hout64 hNot).2,
        fun rlo rhi a₀ a₁ mc hrlo _ _ _ hrNe hmc =>
        wideBuilder_pure2
          (by
            cases hOp : u.op <;>
              first
              | exact absurd hOp hNot
              | simpa [hOp, unWwBuilder] using hmc)
          ⟨rfl, fun d hd => by
            simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
            omega⟩
          (by simp [runPure, seqs, Frame.set_slots, hrNe, hAtom.2.lo])
          (by
            simp [runPure, seqs, Frame.set_slots, operand_eval_set_ge hAhiBelow hrlo, hAtom.2.hi])⟩

end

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

/-- Outcome proved by the per-operator helpers of `un_sim_wide_in` for narrow results. This is
proof-only evidence. -/
private structure UnWnCaseOut (u : UnSimCtx .w32) (alo : Flat.Operand) (fst₁ : Flat.State 32)
    (n : Nat) : Prop where
  /-- Core result equals `.scalar (unResult u.op u.ty) n` -/
  valEq : u.val = .scalar (unResult u.op u.ty) n
  /-- `n` fits in `unResult u.op u.ty` -/
  valLt : n < (unResult u.op u.ty).size .w32
  /-- `unWnMake` stores the result word into any destination slot `t` -/
  makes :
    ∀ t,
      Reaches u.base.run.flat (unWnMake u.op alo t) fst₁
        { fst₁ with frame := fst₁.frame.set t (BitVec.ofNat 32 ((unResult u.op u.ty).word .w32 n)) }

section

variable {base : ExpSimCtx .w32} {target ty : Scalar} {arg : Atom} {x : Nat} {val : Val}
  {alo : Flat.Operand} {fst₁ : Flat.State 32}

/-- Wide-to-narrow `.conv` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_conv (ready : UnSimReady ⟨base, .conv target, ty, arg, x, val⟩)
    (hty64 : ty = .u64 ∨ ty = .i64) (htarget : target ≠ .u64 ∧ target ≠ .i64)
    (halo : alo.eval fst₁.frame = BitVec.ofNat 32 (x % 2 ^ 32)) :
    ∃ n, UnWnCaseOut ⟨base, .conv target, ty, arg, x, val⟩ alo fst₁ n := by
  have lx64 : x < 2 ^ 64 := by
    have lx := ready.argLt
    rcases hty64 with h | h <;> simpa [h, Scalar.size] using lx
  have applied := ready.applied
  cases target with
  | u64 => exact absurd rfl htarget.1
  | i64 => exact absurd rfl htarget.2
  | u8
  | u32
  | usize
  | i32
  | bool =>
    rcases hty64 with h | h <;>
      ( rw [h] at applied
        simp only [Core.UnOp.apply, Scalar.fits, Scalar.toInt, Scalar.size, Scalar.minInt,
          Scalar.maxInt, Scalar.ofInt, Scalar.signed, bne_iff_ne, Bool.and_eq_true,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at applied
        (try split at applied) <;> (try split at applied) <;>
          (try simp only [reduceCtorEq] at applied))
    all_goals
      refine
        ⟨_, by simpa [unResult] using (Option.some.inj applied).symm, by
          simp [unResult, Scalar.size, Width.w32]
          omega, fun t => ?_⟩
      simp only [unWnMake, unResult, word_w32_eq]
      refine
        reaches_mov_of
          (by
            erw [halo]
            congr 1
            try simp only [← Int.ofNat_emod, Int.toNat_natCast]
            try ((try split) <;> omega))

/-- Wide-to-narrow `.convW` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_convW (ready : UnSimReady ⟨base, .convW target, ty, arg, x, val⟩)
    (hty64 : ty = .u64 ∨ ty = .i64) (htarget : target ≠ .u64 ∧ target ≠ .i64)
    (halo : alo.eval fst₁.frame = BitVec.ofNat 32 (x % 2 ^ 32)) :
    ∃ n, UnWnCaseOut ⟨base, .convW target, ty, arg, x, val⟩ alo fst₁ n := by
  have lx64 : x < 2 ^ 64 := by
    have lx := ready.argLt
    rcases hty64 with h | h <;> simpa [h, Scalar.size] using lx
  have applied := ready.applied
  cases target with
  | u64 => exact absurd rfl htarget.1
  | i64 => exact absurd rfl htarget.2
  | bool
  | usize => simp [Core.UnOp.apply, Scalar.hasWrap] at applied
  | u8
  | u32
  | i32 =>
    rcases hty64 with h | h <;>
      ( rw [h] at applied
        simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, ↓reduceIte, Scalar.toInt,
          Scalar.size, Scalar.ofInt, Scalar.signed, Option.some.injEq] at applied)
    all_goals
      refine
        ⟨_, by simpa [unResult] using applied.symm, by
          simp [unResult, Scalar.size]
          first
          | exact Nat.mod_lt _ (by decide)
          | exact Int.toNat_lt (by omega)
          | omega,
          fun t => ?_⟩
      first
      | ( simp only [unWnMake, unResult, word_w32_eq, Scalar.bytes, Scalar.size, Scalar.signed]
          refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
          simp only [Operand.eval_imm]
          erw [mask_lo_255 halo]
          congr 1
          try simp only [Bool.true_and]
          try (split <;> omega))
      | ( simp only [unWnMake, unResult, Scalar.bytes, show ¬4 < 4 by decide, ↓reduceIte,
            word_w32_eq]
          exact
            reaches_mov_of
              (by
                erw [halo]
                congr 1
                try simp only [← Int.ofNat_emod, Int.toNat_natCast]
                try ((try split) <;> omega)))

/-- Case analysis for wide-to-narrow unary operations on 32-bit targets. -/
private theorem un_wn_opCase {u : UnSimCtx .w32} (ready : UnSimReady u)
    (hIn : Width.w32.bytes < u.ty.bytes .w32)
    (hOut : ¬Width.w32.bytes < (unResult u.op u.ty).bytes .w32)
    (halo : alo.eval fst₁.frame = BitVec.ofNat 32 (u.inputVal % 2 ^ 32)) :
    ∃ n, UnWnCaseOut u alo fst₁ n := by
  have hty64 := (width_w32_of_wide hIn).2
  have hout_ne : unResult u.op u.ty ≠ .u64 ∧ unResult u.op u.ty ≠ .i64 := by
    have hSmall := Nat.le_of_not_lt hOut
    exact
      ⟨fun eq => absurd (by rwa [eq] at hSmall) (by decide), fun eq =>
        absurd (by rwa [eq] at hSmall) (by decide)⟩
  rcases u with ⟨base, op, ty, arg, x, val⟩
  dsimp only at hty64 hout_ne halo
  have applied := ready.applied
  dsimp only at applied
  cases op with
  | conv target => exact un_wn_conv ready hty64 hout_ne halo
  | convW target => exact un_wn_convW ready hty64 hout_ne halo
  | toU8
  | toUsize =>
    rcases hty64 with rfl | rfl <;>
      ( simp only [Core.UnOp.apply] at applied
        split at applied <;> (try simp only [reduceCtorEq] at applied))
    all_goals
      rename_i hfit
      have hlt32 : x < 2 ^ 32 := by
        try simp only [Width.max, Width.w32] at hfit
        omega
      refine
        ⟨x, by simpa [unResult] using (Option.some.inj applied).symm, by
          try simp only [Width.max, Width.w32] at hfit
          simp only [unResult, Scalar.size, Width.w32]
          omega, fun t => ?_⟩
      rw [Nat.mod_eq_of_lt hlt32] at halo
      simpa [unWnMake, unResult, word_w32_eq, Width.w32] using reaches_mov_of halo
  | toU8W =>
    rcases hty64 with rfl | rfl <;> simp only [Core.UnOp.apply, Option.some.injEq] at applied
    all_goals
      refine
        ⟨x % 256, by simpa [unResult] using applied.symm, Nat.mod_lt _ (by decide), fun t => ?_⟩
      simp only [unWnMake, unResult, word_w32_eq]
      refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
      simp only [Operand.eval_imm]
      exact mask_lo_255 halo
  | not =>
    rcases hty64 with rfl | rfl <;>
      exact
        absurd rfl
          (by
            first
            | exact hout_ne.1
            | exact hout_ne.2)
  | toU64 => exact absurd rfl hout_ne.1

end

/-- Unpacks the trailing destination bind of `lowerUn` into the destination code and full
statement equality. -/
private theorem lowerUn_tail_ok {d : M Flat.Stmt} {preCode code : Flat.Stmt} {mid after : Alloc}
    (h :
      (do
            let c₂ ← d;
            pure (seqs [.tick 1, preCode, c₂]))
          mid =
        .ok (code, after)) :
    ∃ c₂, d mid = .ok (c₂, after) ∧ code = .seq (.tick 1) (.seq preCode c₂) := by
  obtain ⟨c₂, m₂, h2Step⟩ := simBind_ok h
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  exact ⟨c₂, h2Step.1, by simpa only [seqs] using lowCode.symm⟩

/-- A wide-input unary operation on a 32-bit target simulates for both wide and narrow outputs. -/
private theorem un_sim_wide_in (u : UnSimCtx .w32) (ready : UnSimReady u)
    (hIn : Width.w32.bytes < u.ty.bytes .w32) :
    ∃ fuel,
      Finish u.base.run u.base.low.scope u.base.low.before u.base.chk.ty u.base.low.dest
        u.base.flatState (.value u.val u.base.state.tick)
        (Flat.exec u.base.run.flat fuel u.base.low.code u.base.flatState) := by
  have hScopeW := ready.before.inv.scopeWidth
  have hlow := ready.before.lowered
  simp only [lowerExp_un, Millipede.Lower.lowerUn, hScopeW, hIn, ↓reduceIte] at hlow
  obtain ⟨wRes, mid, hWideStep⟩ := simBind_ok hlow
  obtain ⟨wideCode, alo, ahi⟩ := wRes
  obtain ⟨fst₁, wAtom⟩ :=
    atomWide_word_out (query :=
      ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
          { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
        mid, u.arg, wideCode, alo, ahi, u.ty, u.inputVal⟩)
      ready.before.inv.tick hWideStep.1 ready.argEval hIn
  have rest := hWideStep.2
  by_cases hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32
  · obtain ⟨c₂, h2Ok, lowCode⟩ :=
      lowerUn_tail_ok (d :=
        toDestWide .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unWwBuilder u.op alo ahi))
        (by
          cases hOp : u.op <;> simp only [hOp, unResult] at hOut rest <;>
            simp only [hOut, ↓reduceIte] at rest <;>
            exact rest)
    obtain ⟨n, hCase⟩ := un_ww_opCase ready hIn hOut ⟨hWideStep.1, wAtom⟩
    have gBuilder : ∀ rlo rhi, Grows (unWwBuilder u.op alo ahi rlo rhi) := fun _ _ => by
      cases u.op <;> exact grows_pure _
    rw [lowCode, hCase.valEq]
    exact
      ScalarCommit.toWide
        ⟨ready.before, ready.chkTy, wAtom.fresh, simGrows_atomWide hWideStep.1,
          grows_toDestWide (.scalar (unResult u.op u.ty)) u.base.low.dest (unWwBuilder u.op alo ahi)
            gBuilder mid c₂ u.base.low.after h2Ok,
          hCase.nLt, fun _ r => wAtom.reach.seq r⟩
        hOut (by simpa only [hScopeW] using h2Ok) hCase.makes
  · obtain ⟨c₂, h2Ok, lowCode⟩ :=
      lowerUn_tail_ok (d :=
        toDest .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unWnMake u.op alo))
        (by
          cases hOp : u.op <;> simp only [hOp, unResult] at hOut rest <;>
            simp only [hOut, ↓reduceIte] at rest <;>
            exact rest)
    obtain ⟨n, hCase⟩ := un_wn_opCase ready hIn hOut (by simpa [Width.w32] using wAtom.lo)
    rw [lowCode, hCase.valEq]
    exact
      ScalarCommit.toNarrow
        ⟨ready.before, ready.chkTy, wAtom.fresh, simGrows_atomWide hWideStep.1,
          grows_toDest .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unWnMake u.op alo) _ _ _
            h2Ok,
          hCase.valLt, fun _ r => wAtom.reach.seq r⟩
        (Nat.le_of_not_lt hOut) (by simpa only [hScopeW] using h2Ok) hCase.makes

/-- Builder passed to `toDestWide` for a narrow-to-wide unary operation on a 32-bit target. -/
private def unNwBuilder (op : Core.UnOp) (ty : Scalar) (a : Flat.Operand) (rlo rhi : Nat) :
    M Flat.Stmt :=
  match op with
  | .toU64 => pure (seqs [.mov rlo a, .mov rhi (.imm 0)])
  | _ =>
    if ty == .i32 then pure (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)])
    else pure (seqs [.mov rlo a, .mov rhi (.imm 0)])

/-- Arithmetic right shift by 31 yields the high 32-bit word of a sign-extended 32-bit value. -/
private theorem sar31_high_word {x n : Nat} (hxLt : x < 2 ^ 32)
    (hSigned : x < 2 ^ 31 ∧ n = x ∨ 2 ^ 31 ≤ x ∧ n = 2 ^ 64 - 2 ^ 32 + x) :
    BitVec.sshiftRight (BitVec.ofNat 32 x) 31 = BitVec.ofNat 32 (n / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rcases hSigned with ⟨hlt, hn⟩ | ⟨hge, hn⟩ <;> rw [hn]
  · have hmsb : (BitVec.ofNat 32 x).msb = false := by
      simp [BitVec.msb_eq_toNat, Nat.mod_eq_of_lt hxLt]
      omega
    simp [BitVec.toNat_sshiftRight, BitVec.toNat_ofNat, hmsb, Nat.mod_eq_of_lt hxLt,
      Nat.div_eq_of_lt hxLt, Nat.shiftRight_eq_div_pow]
    omega
  · have hmsb : (BitVec.ofNat 32 x).msb = true := by
      simp [BitVec.msb_eq_toNat, Nat.mod_eq_of_lt hxLt]
      omega
    rw [show (2 ^ 64 - 2 ^ 32 + x) / 2 ^ 32 = 2 ^ 32 - 1 by omega]
    simp [BitVec.toNat_sshiftRight, BitVec.toNat_ofNat, hmsb, Nat.mod_eq_of_lt hxLt]
    omega

/-- Any slot referenced by an operand lowered via `atomOperand` lies below the allocator's new
`nextSlot`. -/
private theorem atomOperand_slots_below {width : Width} {q : AtomWordQuery width}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (hOp : atomOperand q.invCtx.scope q.atom q.invCtx.alloc = .ok ((q.code, q.operand), q.after)) :
    ∀ m ∈ operandSlots q.operand, m < q.after.nextSlot := fun m hm => by
  cases hOpKind : q.operand with
  | imm _ => simp [hOpKind, operandSlots] at hm
  | slot k =>
    simp only [hOpKind, operandSlots, List.mem_singleton] at hm
    subst hm
    exact atomOperand_below inv ⟨q.atom, q.code, m, q.after⟩ (by simpa [hOpKind] using hOp)

section

variable {u : UnSimCtx .w32} {mid : Alloc} {opCode : Flat.Stmt} {a : Flat.Operand}
  {fst₁ : Flat.State 32} {rlo rhi n : Nat} {a₀ a₁ : Alloc} {mc : Flat.Stmt}

/-- Zero-extending a 32-bit operand `a` into `(rlo, rhi)` satisfies `WideBuilderStep`. -/
private theorem un_nw_zero_step (lx32 : u.inputVal < 2 ^ 32)
    (hWord : a.eval fst₁.frame = BitVec.ofNat 32 u.inputVal) (hrNe : rlo ≠ rhi)
    (hmc : (pure (seqs [.mov rlo a, .mov rhi (.imm 0)]) : M Flat.Stmt) a₀ = .ok (mc, a₁)) :
    ∃ fst' charged, WideBuilderStep u.base.run.flat a₀ a₁ mc rlo rhi u.inputVal fst₁ fst' charged :=
  wideBuilder_pure2 hmc
    ⟨rfl, fun d hd => by
      simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
      omega⟩
    (by simp [runPure, seqs, Frame.set_slots, hrNe, Nat.mod_eq_of_lt lx32, hWord])
    (by simp [runPure, seqs, Frame.set_slots, Operand.eval_imm, Nat.div_eq_of_lt lx32])

/-- Sign-extending a 32-bit operand `a` into `(rlo, rhi)` via `sar 31` satisfies
`WideBuilderStep`. -/
private theorem un_nw_sign_step
    (hSigned :
      u.inputVal < 2 ^ 32 ∧
        (u.inputVal < 2 ^ 31 ∧ n = u.inputVal ∨
          2 ^ 31 ≤ u.inputVal ∧ n = 2 ^ 64 - 2 ^ 32 + u.inputVal))
    (hWord :
      a.eval fst₁.frame = BitVec.ofNat 32 u.inputVal ∧ ∀ m ∈ operandSlots a, m < mid.nextSlot)
    (hSlots : mid.nextSlot ≤ rlo ∧ rlo ≠ rhi)
    (hmc : (pure (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)]) : M Flat.Stmt) a₀ = .ok (mc, a₁)) :
    ∃ fst' charged, WideBuilderStep u.base.run.flat a₀ a₁ mc rlo rhi n fst₁ fst' charged := by
  have hnmod : n % 2 ^ 32 = u.inputVal := by rcases hSigned.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  exact
    wideBuilder_pure2 hmc
      ⟨rfl, fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega⟩
      (by simp [runPure, seqs, Frame.set_slots, hSlots.2, hnmod, hWord.1])
      (by
        dsimp only [runPure, seqs]
        simp only [Frame.set_slots, ↓reduceIte, Operand.eval_imm,
          operand_eval_set_ge hWord.2 hSlots.1, hWord.1, Flat.BinOp.eval]
        exact sar31_high_word hSigned.1 hSigned.2)

/-- Case analysis for narrow-to-wide unary operations on 32-bit targets. -/
private theorem un_nw_opCase (ready : UnSimReady u) (hIn : ¬Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32)
    (hAtom :
      atomOperand u.base.low.scope u.arg u.base.low.before = .ok ((opCode, a), mid) ∧
        a.eval fst₁.frame = BitVec.ofNat 32 u.inputVal) :
    ∃ n, WideUnCaseOut u mid (unNwBuilder u.op u.ty a) fst₁ n := by
  have hSmall : u.ty ≠ .u64 ∧ u.ty ≠ .i64 ∧ u.inputVal < 2 ^ 32 := by
    have lx := ready.argLt
    cases hTy : u.ty <;> simp_all [Scalar.bytes, Width.bytes, Scalar.size, Width.w32] <;> omega
  have hout64 := (width_w32_of_wide hOut).2
  have below : ∀ m ∈ operandSlots a, m < mid.nextSlot :=
    atomOperand_slots_below (q :=
      ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
          { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
        mid, u.arg, opCode, a, u.ty, u.inputVal⟩)
      ready.before.inv.tick hAtom.1
  have applied := ready.applied
  cases hOp : u.op with
  | conv target
  | convW target =>
    rw [hOp] at applied hout64
    simp only [unResult] at hout64
    have hv :
      u.val = .scalar target (Scalar.ofInt .w32 target (Scalar.toInt .w32 u.ty u.inputVal)) := by
      simp only [Core.UnOp.apply] at applied
      split at applied <;> (try cases applied)
      exact (Option.some.inj applied).symm
    obtain ⟨nLt, hCases⟩ := un_narrow_to_wide_val hout64 ⟨hSmall.1, hSmall.2.1⟩ ready.argLt
    refine
      ⟨_, by simpa [hOp, unResult] using hv, by simpa [hOp, unResult] using nLt,
        fun rlo rhi a₀ a₁ mc hrlo _ _ _ hrNe hmc => ?_⟩
    rcases hCases with ⟨hI32, hSigned⟩ | ⟨hne, hEq, _⟩
    · exact
        un_nw_sign_step (mid := mid) ⟨hSmall.2.2, hSigned⟩ ⟨hAtom.2, below⟩ ⟨hrlo, hrNe⟩
          (by simpa [hOp, unNwBuilder, hI32] using hmc)
    · rw [hEq]
      exact un_nw_zero_step hSmall.2.2 hAtom.2 hrNe (by simpa [hOp, unNwBuilder, hne] using hmc)
  | toU64 =>
    rw [hOp] at applied
    cases hTy : u.ty <;>
      first
      | exact absurd hTy hSmall.1
      | exact absurd hTy hSmall.2.1
      | ( simp only [Core.UnOp.apply, Option.some.injEq] at applied
          exact
            ⟨u.inputVal, by simpa [hOp, unResult] using applied.symm, by
              simp [hOp, unResult, Scalar.size]
              omega, fun rlo rhi a₀ a₁ mc hrlo _ _ _ hrNe hmc =>
              un_nw_zero_step hSmall.2.2 hAtom.2 hrNe (by simpa [unNwBuilder] using hmc)⟩)
  | not
  | toU8
  | toU8W
  | toUsize =>
    rw [hOp] at hout64
    rcases hout64 with h | h <;> simp [unResult, hSmall.1, hSmall.2.1] at h

end

/-- A narrow-input unary operation simulates for both wide and narrow outputs. -/
private theorem un_sim_narrow_in {width : Width} {u : UnSimCtx width} (ready : UnSimReady u)
    (hIn : ¬width.bytes < u.ty.bytes width) :
    ∃ fuel,
      Finish u.base.run u.base.low.scope u.base.low.before u.base.chk.ty u.base.low.dest
        u.base.flatState (.value u.val u.base.state.tick)
        (Flat.exec u.base.run.flat fuel u.base.low.code u.base.flatState) := by
  have hScopeW := ready.before.inv.scopeWidth
  have hlow := ready.before.lowered
  simp only [lowerExp_un, Millipede.Lower.lowerUn, hScopeW, hIn, ↓reduceIte] at hlow
  obtain ⟨opRes, mid, hOpStep⟩ := simBind_ok hlow
  obtain ⟨fst₁, wOp⟩ :=
    atomOperand_word_view
      ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
          { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
        mid, u.arg, opRes.1, opRes.2, u.ty, u.inputVal⟩
      ready.before.inv.tick hOpStep.1 ready.argEval
  have rest := hOpStep.2
  by_cases hOut : width.bytes < (unResult u.op u.ty).bytes width
  · obtain ⟨rfl, -⟩ := width_w32_of_wide hOut
    obtain ⟨c₂, h2Ok, lowCode⟩ :=
      lowerUn_tail_ok (d :=
        toDestWide .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest
          (unNwBuilder u.op u.ty opRes.2))
        (by
          cases hOp : u.op <;> simp only [hOp, unResult] at hOut rest <;>
            simp only [hOut, ↓reduceIte] at rest <;>
            exact rest)
    obtain ⟨n, hCase⟩ :=
      un_nw_opCase ready hIn hOut
        ⟨hOpStep.1, by
          have hw := wOp.word
          rw [word_w32_eq] at hw
          exact hw⟩
    have gBuilder : ∀ rlo rhi, Grows (unNwBuilder u.op u.ty opRes.2 rlo rhi) := fun _ _ => by
      cases u.op <;>
        first
        | exact grows_pure _
        | (by_cases h : u.ty == .i32 <;> simp [unNwBuilder, h, grows_pure])
    rw [lowCode, hCase.valEq]
    exact
      ScalarCommit.toWide
        ⟨ready.before, ready.chkTy, wOp.fresh, simGrows_atomOperand hOpStep.1,
          grows_toDestWide (.scalar (unResult u.op u.ty)) u.base.low.dest
            (unNwBuilder u.op u.ty opRes.2) gBuilder _ _ _ h2Ok,
          hCase.nLt, fun _ r => wOp.reach.seq r⟩
        hOut (by simpa only [hScopeW] using h2Ok) hCase.makes
  · obtain ⟨c₂, h2Ok, lowCode⟩ :=
      lowerUn_tail_ok (d :=
        toDest width (.scalar (unResult u.op u.ty)) u.base.low.dest
          (unMake width u.op u.ty opRes.2))
        (by
          cases hOp : u.op <;> simp only [hOp, unResult] at hOut rest <;>
            simp only [hOut, ↓reduceIte] at rest <;>
            exact rest)
    obtain ⟨vEq, vLt, makes⟩ :=
      un_reaches (ctx := u.base.run.flat) (op := u.op) (ty := u.ty)
        ⟨Nat.le_of_not_lt hIn, Nat.le_of_not_lt hOut, wOp.word, ready.argLt, ready.applied⟩
    rw [lowCode, vEq]
    exact
      ScalarCommit.toNarrow
        ⟨ready.before, ready.chkTy, wOp.fresh, simGrows_atomOperand hOpStep.1,
          grows_toDest width (.scalar (unResult u.op u.ty)) u.base.low.dest
            (unMake width u.op u.ty opRes.2) _ _ _ h2Ok,
          vLt, fun _ r => wOp.reach.seq r⟩
        (Nat.le_of_not_lt hOut) (by simpa only [hScopeW] using h2Ok) makes

/-- A unary operation simulates by computing the Core result and storing it via `toDest`. -/
public theorem un_sim (width : Width) (op : Core.UnOp) (ty : Scalar) (arg : Atom) :
    ExpSim width (.un op ty arg) := by
  intro run low chk st fst out before eval
  have chkTy := un_sim_chkTy (ctx := ⟨run, low, chk, st, fst⟩) before
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  cases hx : arg.evalScalar width st.cells ty with
  | none => simp [hx] at eval
  | some x =>
    obtain ⟨val, applied, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [hx] using eval)
    have vx := Atom.evalScalar_eval hx
    have ready : UnSimReady ⟨⟨run, low, chk, st, fst⟩, op, ty, arg, x, val⟩ :=
      ⟨before, chkTy, vx, before.inv.tick.atom_lt vx, applied⟩
    by_cases hIn : width.bytes < ty.bytes width
    · obtain ⟨rfl, -⟩ := width_w32_of_wide hIn
      exact un_sim_wide_in _ ready hIn
    · exact un_sim_narrow_in ready hIn

end Millipede.Lower.Sim
