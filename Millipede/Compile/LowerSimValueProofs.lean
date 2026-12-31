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

/-- Context for committing an evaluated result after the leading `.tick 1` and temporary operand
code via `toDest`, `toDestWide`, a memory tail, or `.none`. This is data. -/
public structure EvalCommit (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- Core expression being lowered -/
  exp : Exp
  /-- Flat state after operand evaluation -/
  fst₁ : Flat.State width.bits
  /-- allocator state after operand evaluation -/
  mid : Alloc
  /-- checked result type -/
  ty : Ty
  /-- Core result value -/
  val : Val
  /-- lowered destination-store statement -/
  code : Flat.Stmt
  /-- full lowered statement after the leading `.tick 1` -/
  rest : Flat.Stmt

/-- Pre-commit readiness evidence for `EvalCommit`. This is proof-only evidence. -/
public structure EvalCommit.Ready {width : Width} (c : EvalCommit width) : Prop where
  /-- pre-state invariant for the expression -/
  before : Before c.base.run c.base.low c.base.chk c.exp c.base.state c.base.flatState
  /-- checked expression type is `some c.ty` -/
  chkTy : c.base.chk.ty = some c.ty
  /-- operand evaluation touches only temporaries above `c.base.low.before` -/
  fresh :
    OnlyFresh c.base.low.before { c.base.flatState with cost := c.base.flatState.cost + 1 } c.fst₁
  /-- allocator grew across operand evaluation -/
  grows₁ : Alloc.Grows c.base.low.before c.mid
  /-- allocator grew across destination lowering -/
  grows₂ : Alloc.Grows c.mid c.base.low.after
  /-- prepends operand evaluation to the destination store statement -/
  seqDest :
    ∀ fst₂,
      Reaches c.base.run.flat c.code c.fst₁ fst₂ →
        Reaches c.base.run.flat c.rest { c.base.flatState with cost := c.base.flatState.cost + 1 }
          fst₂

/-- Invocation parameters for a 64-bit wide destination builder `(rlo, rhi) ↦ make rlo rhi`. This
is data. -/
private structure WideBuilderCall where
  /-- low result slot -/
  rlo : Nat
  /-- high result slot -/
  rhi : Nat
  /-- allocator before running the builder -/
  a₀ : Alloc
  /-- allocator after running the builder -/
  a₁ : Alloc
  /-- lowered builder statement -/
  mc : Flat.Stmt

/-- Preconditions for invoking a 64-bit wide destination builder at fresh slots `(w.rlo, w.rhi)`.
This is proof-only evidence. -/
private structure WideBuilderReq (mid : Alloc) (make : Nat → Nat → M Flat.Stmt)
    (w : WideBuilderCall) : Prop where
  /-- low result slot lies at or above `mid.nextSlot` -/
  loGe : mid.nextSlot ≤ w.rlo
  /-- high result slot lies at or above `mid.nextSlot` -/
  hiGe : mid.nextSlot ≤ w.rhi
  /-- low result slot is allocated before `w.a₀` -/
  loLt : w.rlo < w.a₀.nextSlot
  /-- high result slot is allocated before `w.a₀` -/
  hiLt : w.rhi < w.a₀.nextSlot
  /-- destination slots are distinct -/
  ne : w.rlo ≠ w.rhi
  /-- builder lowered to `(w.mc, w.a₁)` -/
  lowered : make w.rlo w.rhi w.a₀ = .ok (w.mc, w.a₁)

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

/-- A term with a type starts, after its tick, as `TermStart` says, keeping `DestOk` across the
cost tick via `DestOk.keep`. -/
public theorem Before.start {width : Width} {c : BeforeCtx width} {ty : Ty}
    (before : Before c.run c.low c.chk c.exp c.state c.flatState) (typed : c.chk.ty = some ty) :
    TermStart c.run c.low.scope c.low.before c.low.after c.state.tick
      { c.flatState with cost := c.flatState.cost + 1 } ty c.low.dest :=
  ⟨before.inv.tick,
    ((before.dest ty typed).keep (Keeps.tick (ty := none) (dest := .none)) (Alloc.Grows.refl _)).1,
    before.fits⟩

/-- Post-tick evaluation stage ready to store a value into `c.low.dest`. This is data. -/
public structure StoreStage (width : Width) where
  /-- Flat state after temporary operand evaluation -/
  fst₁ : Flat.State width.bits
  /-- checked result type -/
  ty : Ty
  /-- allocator state after temporary operand evaluation -/
  mid : Alloc
  /-- Core result value -/
  val : Val
  /-- full lowered statement after the leading `.tick 1` -/
  rest : Flat.Stmt

/-- Pre-store readiness evidence for `Before.storesCharged` and `Before.stores`. This is proof-only
evidence. -/
public structure StorePrep {width : Width} (c : BeforeCtx width) (s : StoreStage width) : Prop where
  /-- checked expression type is `some s.ty` -/
  typed : c.chk.ty = some s.ty
  /-- operand evaluation touches only temporaries above `c.low.before` -/
  fresh : OnlyFresh c.low.before { c.flatState with cost := c.flatState.cost + 1 } s.fst₁
  /-- allocator grows across operand evaluation -/
  grows₁ : Alloc.Grows c.low.before s.mid
  /-- allocator grows across storing into the destination -/
  grows₂ : Alloc.Grows s.mid c.low.after
  /-- unit type forces unit value -/
  unit : s.ty = .unit → s.val = .unit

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
`Stored` describes, and what it stores, from a destination ready for the value. The proof
combines `Before.start`, `stored_finish`, `Finish.after`, and `Finish.charge`. -/
public theorem Before.storesCharged {width : Width} {c : BeforeCtx width} {s : StoreStage width}
    (before : Before c.run c.low c.chk c.exp c.state c.flatState) (prep : StorePrep c s)
    (store :
      StoreReady c.run c.low.scope s.mid c.state.tick s.fst₁ s.ty c.low.dest →
        ∃ fst₂ charged,
          charged ≤ c.low.after.work ∧
            Reaches c.run.flat s.rest { c.flatState with cost := c.flatState.cost + 1 }
              { fst₂ with cost := fst₂.cost + charged } ∧
            Stored (homeIn c.run c.low.scope) s.mid s.ty s.val s.fst₁ fst₂ c.low.dest) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.flatState
        (.value s.val c.state.tick)
        (Flat.exec c.run.flat fuel (.seq (.tick 1) s.rest) c.flatState) := by
  have start := before.start prep.typed
  have keep := start.dest.keep (prep.fresh.keeps (ty := none)) prep.grows₁
  have ready : StoreReady c.run c.low.scope s.mid c.state.tick s.fst₁ s.ty c.low.dest :=
    ⟨(prep.fresh.inv start.inv).realloc (start.inv.allocated.grow prep.grows₁), keep.1,
      Nat.le_trans prep.grows₂.size start.fits⟩
  obtain ⟨fst₂, charged, sOut⟩ :=
    chargedStep_view (req :=
      ⟨c.run.flat, s.rest, { c.flatState with cost := c.flatState.cost + 1 }⟩) (store ready)
  rw [prep.typed]
  refine
    finish_after_tick
      ⟨c.run, c.low.scope, c.low.before, some s.ty, c.low.dest, c.flatState,
        { fst₂ with cost := fst₂.cost + charged }, .value s.val c.state.tick, s.rest⟩
      sOut.reach
      (((stored_finish ready sOut.postOk prep.unit).after
            ⟨prep.fresh.keeps, prep.grows₁, start.inv.allocated, fun _ _ => keep.2⟩).charge
        ?_)
  -- the word loops are paid for by the term's step
  simpa [sOut.postOk.cost, prep.fresh.cost, State.tick, Outcome.value] using
    charge_le before.inv.cost (Nat.le_trans sOut.workLe before.workFits)

/-- `Before.storesCharged` for code that charges nothing after the tick, delegating with zero
extra charge. -/
public theorem Before.stores {width : Width} {c : BeforeCtx width} {s : StoreStage width}
    (before : Before c.run c.low c.chk c.exp c.state c.flatState) (prep : StorePrep c s)
    (store :
      StoreReady c.run c.low.scope s.mid c.state.tick s.fst₁ s.ty c.low.dest →
        ∃ fst₂,
          Reaches c.run.flat s.rest { c.flatState with cost := c.flatState.cost + 1 } fst₂ ∧
            Stored (homeIn c.run c.low.scope) s.mid s.ty s.val s.fst₁ fst₂ c.low.dest) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.flatState
        (.value s.val c.state.tick)
        (Flat.exec c.run.flat fuel (.seq (.tick 1) s.rest) c.flatState) :=
  before.storesCharged prep fun ready =>
    let ⟨fst₂, reach, stored⟩ := store ready
    ⟨fst₂, 0, Nat.zero_le _, reach, stored⟩

/-- Commits an `EvalCommit` whose destination is `.none`, via `Before.stores` and `OnlyFresh.refl`. -/
public theorem EvalCommit.Ready.toNone {width : Width} {c : EvalCommit width} (hc : c.Ready)
    (hDest : c.base.low.dest = .none) (hUnit : c.ty = .unit → c.val = .unit)
    (hReach :
      Reaches c.base.run.flat c.rest { c.base.flatState with cost := c.base.flatState.cost + 1 }
        c.fst₁) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState (.value c.val c.base.state.tick)
        (Flat.exec c.base.run.flat fuel (.seq (.tick 1) c.rest) c.base.flatState) := by
  refine
    Before.stores (c := ⟨c.base.run, c.base.low, c.base.chk, c.exp, c.base.state, c.base.flatState⟩)
      (s := ⟨c.fst₁, c.ty, c.mid, c.val, c.rest⟩) hc.before
      ⟨hc.chkTy, hc.fresh, hc.grows₁, hc.grows₂, hUnit⟩ fun _ => by
      rw [hDest]
      exact ⟨c.fst₁, hReach, OnlyFresh.refl c.mid c.fst₁⟩

/-- Writable destination byte span `[slots addr + off, +span)` fitting in the address space. This
is proof-only evidence. -/
public structure DestSpan {w : Nat} (fst : Flat.State w) (addr off span : Nat) : Prop where
  /-- destination span does not wrap the address space -/
  fits : (fst.frame.slots addr).toNat + off + span ≤ 2 ^ w
  /-- destination span is writable in memory -/
  writable : fst.mem.writable ((fst.frame.slots addr).toNat + off) span = true

/-- Target parameters for `EvalCommit.Ready.toMem`: post-computation state, destination slot and
offset, and split computation/tail statements. This is data. -/
public structure MemCommitSpec (width : Width) where
  /-- Flat state after the pure or fresh-footprint computation -/
  fst₃ : Flat.State width.bits
  /-- destination base address slot -/
  addr : Nat
  /-- destination byte offset -/
  off : Nat
  /-- computation statement before the memory tail -/
  compCode : Flat.Stmt
  /-- memory tail statement writing the value encoding -/
  tailCode : Flat.Stmt

/-- Memory-destination commit specification for `EvalCommit.Ready.toMem`: a pure or fresh-footprint
computation followed by a memory tail writing the value's encoding at `.mem m.addr m.off`. This is
proof-only evidence. -/
public structure MemCommitPlan {width : Width} (c : EvalCommit width) (m : MemCommitSpec width) :
    Prop where
  /-- destination is `.mem m.addr m.off` -/
  destEq : c.base.low.dest = .mem m.addr m.off
  /-- destination code sequences `m.compCode` and `m.tailCode` -/
  codeEq : c.code = m.compCode.seq m.tailCode
  /-- value type occupies positive bytes -/
  sizePos : 0 < c.ty.size width
  /-- computation statement reaches `m.fst₃` -/
  compReach : Reaches c.base.run.flat m.compCode c.fst₁ m.fst₃
  /-- computation preserves everything outside `Footprint.fresh c.mid.nextSlot` -/
  compFrame : FramePreserved (Footprint.fresh c.mid.nextSlot) 0 c.fst₁ m.fst₃
  /-- tail statement writes the encoded bytes once the destination span is valid -/
  tail :
    DestSpan m.fst₃ m.addr m.off (c.ty.size width) →
      ∃ enc,
        Ty.encodeIn width (homeIn c.base.run c.base.low.scope) c.ty c.val = some enc ∧
          Reaches c.base.run.flat m.tailCode m.fst₃
            { m.fst₃ with
              mem := m.fst₃.mem.writeBytes ((m.fst₃.frame.slots m.addr).toNat + m.off) enc }

/-- Commits an `EvalCommit` to a memory destination after a fresh-footprint computation and memory
tail, via `Before.stores` and `DestOk.room`. -/
public theorem EvalCommit.Ready.toMem {width : Width} {c : EvalCommit width}
    {m : MemCommitSpec width} (hc : c.Ready) (p : MemCommitPlan c m) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState (.value c.val c.base.state.tick)
        (Flat.exec c.base.run.flat fuel (.seq (.tick 1) c.rest) c.base.flatState) := by
  have start :=
    Before.start (c := ⟨c.base.run, c.base.low, c.base.chk, c.exp, c.base.state, c.base.flatState⟩)
      hc.before hc.chkTy
  have hDest := start.dest
  rw [p.destEq] at hDest
  have addrBelow : m.addr < c.mid.nextSlot :=
    Nat.lt_of_lt_of_le (hDest.reads m.addr (by simp [destReads])) hc.grows₁.slots
  have notUnit : c.ty = .unit → c.val = .unit := fun hu => by
    have := p.sizePos
    simp [hu, Ty.size, Ty.shape] at this
  refine
    Before.stores (c := ⟨c.base.run, c.base.low, c.base.chk, c.exp, c.base.state, c.base.flatState⟩)
      (s := ⟨c.fst₁, c.ty, c.mid, c.val, c.rest⟩) hc.before
      ⟨hc.chkTy, hc.fresh, hc.grows₁, hc.grows₂, notUnit⟩ fun ready => ?_
  dsimp only at ready ⊢
  rw [p.destEq] at ready ⊢
  obtain ⟨fits, writable⟩ := DestOk.room ready p.sizePos
  have addrSame := p.compFrame.slots m.addr (Nat.not_le.2 addrBelow)
  have memSame := p.compFrame.mem rfl
  obtain ⟨enc, encOk, tail⟩ := p.tail ⟨by rwa [addrSame], by rwa [addrSame, memSame]⟩
  have eff :
    effectiveAddr (c.fst₁.frame.slots m.addr) m.off = (c.fst₁.frame.slots m.addr).toNat + m.off :=
    effectiveAddr_ofNat
      (by
        have := p.sizePos
        omega)
      rfl
  exact
    ⟨{ m.fst₃ with mem := m.fst₃.mem.writeBytes ((m.fst₃.frame.slots m.addr).toNat + m.off) enc },
      hc.seqDest _
        (by
          rw [p.codeEq]
          exact p.compReach.seq tail),
      enc, encOk, fun j hj => p.compFrame.slots j (Nat.not_le.2 hj), p.compFrame.dataAddr, by
      simp only [eff, addrSame, memSame], p.compFrame.world, by simpa using p.compFrame.cost⟩

/-- Target scalar value and narrow statement builder for `EvalCommit.Ready.toNarrow`. This is
data. -/
private structure NarrowTarget where
  /-- scalar result type -/
  scalar : Scalar
  /-- numeric Core result -/
  val : Nat
  /-- statement builder writing the result word to slot `t` -/
  make : Nat → Flat.Stmt

/-- Proof obligations for committing a word-sized scalar `NarrowTarget` via `toDest`. This is
proof-only evidence. -/
private structure NarrowTarget.Ok {width : Width} (c : EvalCommit width) (t : NarrowTarget) :
    Prop where
  /-- checked type matches `t.scalar` -/
  tyEq : c.ty = .scalar t.scalar
  /-- Core value matches `.scalar t.scalar t.val` -/
  valEq : c.val = .scalar t.scalar t.val
  /-- numeric value fits in `t.scalar` -/
  inRange : t.val < t.scalar.size width
  /-- scalar fits in one machine word -/
  small : t.scalar.bytes width ≤ width.bytes
  /-- `toDest` lowered the destination commit -/
  destOk :
    toDest c.base.low.scope.width (.scalar t.scalar) c.base.low.dest t.make c.mid =
      .ok (c.code, c.base.low.after)
  /-- `t.make dst` writes `t.scalar.word width t.val` to slot `dst` -/
  makes :
    ∀ dst,
      Reaches c.base.run.flat (t.make dst) c.fst₁
        { c.fst₁ with
          frame := c.fst₁.frame.set dst (BitVec.ofNat width.bits (t.scalar.word width t.val)) }

/-- Commits a word-sized scalar `EvalCommit` via `toDest_stored` directly into `Finish`. -/
private theorem EvalCommit.Ready.toNarrow {width : Width} {c : EvalCommit width} {t : NarrowTarget}
    (hc : c.Ready) (ht : t.Ok c) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState (.value c.val c.base.state.tick)
        (Flat.exec c.base.run.flat fuel (.seq (.tick 1) c.rest) c.base.flatState) := by
  refine
    Before.stores (c := ⟨c.base.run, c.base.low, c.base.chk, c.exp, c.base.state, c.base.flatState⟩)
      (s := ⟨c.fst₁, c.ty, c.mid, c.val, c.rest⟩) hc.before
      ⟨hc.chkTy, hc.fresh, hc.grows₁, hc.grows₂, by simp [ht.tyEq]⟩ fun ready => ?_
  have hDestW :
    toDest width (.scalar t.scalar) c.base.low.dest t.make c.mid =
      .ok (c.code, c.base.low.after) := by
    simpa only [hc.before.inv.scopeWidth] using ht.destOk
  rw [ht.tyEq] at ready ⊢
  rw [ht.valEq]
  obtain ⟨fst₂, reach₂, stored⟩ :=
    toDest_stored ready (word := t.scalar.word width t.val) (v := .scalar t.scalar t.val)
      ⟨by simp [Ty.admits, ht.inRange], by simp [wordOf, ht.small], ht.makes, hDestW⟩
  exact ⟨fst₂, hc.seqDest fst₂ reach₂, stored⟩

/-- Target 64-bit scalar value and monadic limb builder for `EvalCommit.Ready.toWide`. This is
data. -/
private structure WideTarget where
  /-- 64-bit scalar result type -/
  scalar : Scalar
  /-- numeric Core result -/
  val : Nat
  /-- monadic builder computing low and high 32-bit limbs -/
  make : Nat → Nat → M Flat.Stmt

/-- Commits a 64-bit scalar `EvalCommit` on a 32-bit target via `toDestWide_stored` into `Finish`. -/
private theorem EvalCommit.Ready.toWide {c : EvalCommit .w32} {t : WideTarget} (hc : c.Ready)
    (hScalar :
      c.ty = .scalar t.scalar ∧ c.val = .scalar t.scalar t.val ∧ t.val < t.scalar.size .w32)
    (hDest :
      Width.w32.bytes < t.scalar.bytes .w32 ∧
        toDestWide c.base.low.scope.width (.scalar t.scalar) c.base.low.dest t.make c.mid =
          .ok (c.code, c.base.low.after))
    (makes :
      ∀ w,
        WideBuilderReq c.mid t.make w →
          ∃ fst' charged,
            WideBuilderStep c.base.run.flat w.a₀ w.a₁ w.mc w.rlo w.rhi t.val c.fst₁ fst' charged) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState (.value c.val c.base.state.tick)
        (Flat.exec c.base.run.flat fuel (.seq (.tick 1) c.rest) c.base.flatState) := by
  obtain ⟨hTy, hVal, inRange⟩ := hScalar
  obtain ⟨wide, hDestOk⟩ := hDest
  refine
    Before.storesCharged (c :=
      ⟨c.base.run, c.base.low, c.base.chk, c.exp, c.base.state, c.base.flatState⟩) (s :=
      ⟨c.fst₁, c.ty, c.mid, c.val, c.rest⟩) hc.before
      ⟨hc.chkTy, hc.fresh, hc.grows₁, hc.grows₂, by simp [hTy]⟩ fun ready => ?_
  have hW : c.base.low.scope.width = .w32 := hc.before.inv.scopeWidth
  have hDestW :
    toDestWide .w32 (.scalar t.scalar) c.base.low.dest t.make c.mid =
      .ok (c.code, c.base.low.after) := by
    rw [hW] at hDestOk
    exact hDestOk
  rw [hTy] at ready ⊢
  rw [hVal]
  obtain ⟨fst₂, charged, tdOut⟩ :=
    toDestWide_stored ready
      ⟨wide, by simp [Ty.admits, inRange], fun rlo rhi a₀ a₁ mc h1 h2 h3 h4 h5 h6 =>
        makes ⟨rlo, rhi, a₀, a₁, mc⟩ ⟨h1, h2, h3, h4, h5, h6⟩, hDestW⟩
  exact
    ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) tdOut.workLe, hc.seqDest _ tdOut.reach,
      tdOut.stored⟩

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

/-- Extracts the `Src` component from a `pure` `atomSrc` equality. -/
private theorem pure_src_eq {c₁ c₂ : Flat.Stmt} {s₁ s₂ : Src} {t₁ t₂ : Ty} {a₁ a₂ : Alloc}
    (h : (pure (c₁, s₁, t₁) : M _) a₁ = .ok ((c₂, s₂, t₂), a₂)) : s₁ = s₂ :=
  (Prod.mk.inj (Prod.mk.inj (M.pure_ok.1 h).1).2).1

/-- An `atomSrc` source is apart from any pre-existing pair destination slot. -/
private theorem atomSrc_pair_apart {width : Width} {base : ExpSimCtx width} {call : AtomSrcCall}
    (before : Before base.run base.low base.chk (.atom call.atom) base.state base.flatState)
    (chkTy : base.chk.ty = some call.expectedTy)
    (srcOk :
      atomSrc base.low.scope call.atom base.low.before =
        .ok ((call.code, call.src, call.ty), call.mid)) :
    (∀ lo hi g, call.src = .wide lo hi → base.low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ slot off g, call.src = .mem slot off → base.low.dest = .pair g → slot ≠ g) := by
  cases hAtom : call.atom with
  | unit =>
    rw [hAtom] at srcOk
    rw [← pure_src_eq srcOk]
    exact ⟨nofun, nofun⟩
  | lit _ _ =>
    rw [hAtom] at srcOk
    simp only [atomSrc] at srcOk
    split at srcOk <;>
      · rw [← pure_src_eq srcOk]
        exact
          ⟨fun _ _ _ h _ => by
            cases h
            try exact nofun, nofun⟩
  | var idx =>
    rw [hAtom] at srcOk
    simp only [atomSrc, varSrc] at srcOk
    cases hv : base.low.scope.vars[idx]? with
    | none => simp [hv] at srcOk
    | some var =>
      simp only [hv] at srcOk
      cases home : var.home with
      | none =>
        simp only [home] at srcOk
        rw [← pure_src_eq srcOk]
        exact ⟨nofun, nofun⟩
      | frame
        _ =>
        have hSrc := pure_src_eq (simFresh_bind_ok (by simpa only [home] using srcOk))
        rw [← hSrc]
        refine ⟨nofun, fun _ _ g hs hd => ?_⟩
        cases hs
        have g_lt := ((before.dest call.expectedTy chkTy).below g (by simp [hd, destSlots])).1
        omega
      | slot n =>
        simp only [home] at srcOk
        rw [← pure_src_eq srcOk]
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
              (before.dest call.expectedTy chkTy).fresh.1 (n + 1) (by simp [hd, destSlots]) _
                (List.mem_of_getElem? (cellsOf_var (run := base.run) hv))
                (by simp [varCell, home, hwideW, Cell.slots])
          · simp only [hwide, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨nofun, nofun⟩
        all_goals exact ⟨nofun, nofun⟩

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
    Before.storesCharged (c := ⟨run, low, chk, .atom a, st, fst⟩) (s :=
      ⟨fst₁, srcTy, mid, val, .seq srcCode copyCode⟩) before
      ⟨chkTy.symm, found.fresh,
        grows_atomSrc low.scope a low.before (srcCode, srcKind, srcTy) mid hSrc.1,
        grows_copy low.scope.width srcTy srcKind low.dest _ _ _ hCopy.1, fun unit => by
        dsimp only at unit
        have hUnit := found.holds
        rw [unit] at hUnit
        exact hUnit.unit⟩
      fun ready => ?_
  dsimp only at ready ⊢
  have copyOk : copy width srcTy srcKind low.dest mid = .ok (copyCode, low.after) := by
    rw [← before.inv.scopeWidth]
    exact hCopy.1
  have pairApart :=
    atomSrc_pair_apart (base := ⟨run, low, chk, st, fst⟩) (call :=
      ⟨a, srcTy, low.before, mid, srcCode, srcKind, srcTy⟩) before chkTy.symm hSrc.1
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

/-- A binary operation on numbers of its type gives a scalar of its result type. -/
private theorem BinOp.apply_fits {width : Width} {bin : ScalarBinCase}
    (h : bin.op.apply width bin.ty bin.lhs bin.rhs = some bin.result)
    (hx : bin.lhs < bin.ty.size width) (hy : bin.rhs < bin.ty.size width) :
    bin.result = .scalar (binResult bin.op bin.ty) (valNumber bin.result) ∧
      valNumber bin.result < (binResult bin.op bin.ty).size width := by
  obtain ⟨k, pow⟩ : ∃ k, bin.ty.size width = 2 ^ k := by
    cases bin.ty <;>
      first
      | exact ⟨64, rfl⟩
      | exact ⟨8, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨width.bits, rfl⟩
      | exact ⟨32, rfl⟩
  have pos : 0 < bin.ty.size width := by omega
  by_cases signed : (bin.ty.signed && bin.op.isSigned) = true
  · simp only [Core.BinOp.apply, signed, ↓reduceIte] at h
    have hSigned : bin.ty.signed = true := by
      simp only [Bool.and_eq_true] at signed
      exact signed.1
    cases bin
    dsimp only at h hSigned hx hy pos pow
    rcases Scalar.signed_cases hSigned with rfl | rfl <;> cases ‹Core.BinOp› <;>
      simp only [Core.BinOp.applySigned, Scalar.result] at h <;>
      (try split at h) <;>
      (try simp only [reduceCtorEq] at h) <;>
      (try obtain rfl := Option.some.inj h) <;>
      simp only [binResult, valNumber, true_and, Scalar.ofInt, Scalar.size] <;>
      first
      | omega
      | (split <;> simp)
  rw [Core.BinOp.apply_of_nat (by simpa using signed)] at h
  cases bin
  dsimp only at h hx hy pos pow
  cases ‹Core.BinOp› <;> simp only [Core.BinOp.applyNat, Scalar.result] at h <;>
    (try split at h) <;>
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

/-- Query parameters for `Inv.atom_scalar`: checker context, atom, checked and evaluated scalars,
and numeric value. This is data. -/
public structure ScalarAtomQuery where
  /-- type checker context -/
  ctx : Check.Ctx
  /-- evaluated atom -/
  atom : Atom
  /-- checked scalar type -/
  expected : Scalar
  /-- evaluated scalar type -/
  actual : Scalar
  /-- evaluated numeric value -/
  val : Nat

/-- Proof obligations for `Inv.atom_scalar`: scope-context agreement, type check, and evaluation.
This is proof-only evidence. -/
public structure ScalarAtomOk {width : Width} (c : InvStateCtx width) (q : ScalarAtomQuery) :
    Prop where
  /-- checker context agrees with `c.scope` -/
  agrees : Agrees c.scope q.ctx
  /-- atom checks at `.scalar q.expected` -/
  typed : Check.atomTy q.ctx q.atom = .ok (.scalar q.expected)
  /-- atom evaluates to `.scalar q.actual q.val` -/
  value : q.atom.eval width c.state.cells = some (.scalar q.actual q.val)

/-- An atom the checker gives a scalar type evaluates to a scalar of that same type. The proof
splits on the atom constructor and matches the cell's `Holds` witness for variables. -/
public theorem Inv.atom_scalar {width : Width} {c : InvStateCtx width} {q : ScalarAtomQuery}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (ok : ScalarAtomOk c q) :
    q.actual = q.expected := by
  have agrees := ok.agrees
  have typed := ok.typed
  have value := ok.value
  cases ha : q.atom with
  | unit =>
    rw [ha] at value
    simp [Atom.eval] at value
  | lit =>
    rw [ha] at typed value
    simp only [Check.atomTy, Atom.eval] at typed value
    split at typed <;> (try cases typed)
    split at value <;> (try cases value)
    simp_all
  | var idx =>
    rw [ha] at typed value
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    simp only [Atom.eval] at value
    cases hc : q.ctx.vars[idx]? with
    | none => simp [hc] at typed
    | some cv =>
      cases hv : c.scope.vars[idx]? with
      | none => simp [hc, hv] at same
      | some
        sv =>
        simp only [hc, hv, List.getElem?_map, Option.map_some, Option.some.injEq,
          Except.ok.injEq] at typed same
        have hHolds := inv.cells.2 idx _ _ (cellsOf_var hv) value
        have hTy : (varCell width c.run.dataAddr sv).ty = .scalar q.expected := by
          dsimp only [varCell]
          split <;> (try split) <;> (try split) <;> simp [← same, typed]
        rcases hCell : varCell width c.run.dataAddr sv with ⟨cty, cp, _⟩
        rw [hCell] at hHolds hTy
        dsimp only at hTy
        subst hTy
        cases cp with
        | none => cases hHolds.1
        | pair _ => exact hHolds.1.symm
        | slot _ =>
          simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq] at hHolds
          exact hHolds.1.1.symm
        | mem _ =>
          obtain ⟨_, enc, -⟩ := hHolds
          simp only [Ty.encodeIn, Ty.encode] at enc
          split at enc <;> cases enc
          exact ‹q.expected = q.actual ∧ _›.1.symm

/-- Evaluated scalar atom triple for `Inv.atom_lt`. This is data. -/
public structure ScalarAtom where
  /-- evaluated atom -/
  atom : Atom
  /-- evaluated scalar type -/
  scalar : Scalar
  /-- evaluated numeric value -/
  val : Nat

/-- An atom whose value is a scalar has a number below its type's size, by inspecting the cell's
`Holds` witness for variables and the literal range guard for literals. -/
public theorem Inv.atom_lt {width : Width} {c : InvStateCtx width} {q : ScalarAtom}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (value : q.atom.eval width c.state.cells = some (.scalar q.scalar q.val)) :
    q.val < q.scalar.size width := by
  cases ha : q.atom with
  | unit =>
    rw [ha] at value
    simp [Atom.eval] at value
  | lit =>
    rw [ha] at value
    simp only [Atom.eval] at value
    split at value <;> cases value
    exact ‹_›
  | var idx =>
    rw [ha] at value
    simp only [Atom.eval] at value
    have lt := (List.getElem?_eq_some_iff.1 value).1
    rw [inv.cells.1] at lt
    have hHolds := inv.cells.2 idx _ _ (List.getElem?_eq_getElem lt) value
    rcases hCell : (cellsOf c.run c.scope)[idx] with ⟨cty, cplace, _⟩
    rw [hCell] at hHolds
    cases cplace with
    | none => simp [Holds] at hHolds
    | pair
      _ =>
      cases cty <;>
        simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHolds
      grind
    | slot _ =>
      cases cty <;> simp [Holds, Ty.admits] at hHolds
      simpa [← hHolds.1.1] using hHolds.1.2
    | mem _ =>
      obtain ⟨_, enc, -⟩ := hHolds
      cases cty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at enc
      split at enc <;> cases enc
      next hMatch => simpa [← hMatch.1] using hMatch.2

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
        simp only [home] at srcOk
        have hAfter := (M.pure_ok.1 srcOk).2
        have hSrc := pure_src_eq srcOk
        rw [← hAfter]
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

/-- Two sequential `atomWide` lowerings and their operand metadata on a 32-bit target. This is
data. -/
public structure WideAtomPair where
  /-- left operand atom -/
  lhs : Atom
  /-- right operand atom -/
  rhs : Atom
  /-- 64-bit scalar type of both atoms -/
  ty : Scalar
  /-- numeric value of the left atom -/
  lhsVal : Nat
  /-- numeric value of the right atom -/
  rhsVal : Nat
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
public structure WideAtomPairOk (c : InvStateCtx .w32) (p : WideAtomPair) : Prop where
  /-- left `atomWide` succeeds -/
  low₁ : atomWide c.scope p.lhs c.alloc = .ok ((p.lhsCode, p.alo, p.ahi), p.afterLhs)
  /-- right `atomWide` succeeds -/
  low₂ : atomWide c.scope p.rhs p.afterLhs = .ok ((p.rhsCode, p.blo, p.bhi), p.afterRhs)
  /-- left atom evaluates to `p.lhsVal` -/
  eval₁ : p.lhs.evalScalar .w32 c.state.cells p.ty = some p.lhsVal
  /-- right atom evaluates to `p.rhsVal` -/
  eval₂ : p.rhs.evalScalar .w32 c.state.cells p.ty = some p.rhsVal
  /-- scalar type is 64-bit -/
  ty64 : p.ty = .u64 ∨ p.ty = .i64

/-- Outcome of evaluating two 64-bit operands sequentially on a 32-bit target. This is proof-only
evidence. -/
public structure WidePairEval (c : InvStateCtx .w32) (p : WideAtomPair) (fst₂ : Flat.State 32) :
    Prop where
  /-- scalar type is 64-bit -/
  ty64 : p.ty = .u64 ∨ p.ty = .i64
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
  /-- `p.lhsVal < 2 ^ 64` -/
  lhsLt64 : p.lhsVal < 2 ^ 64
  /-- `p.rhsVal < 2 ^ 64` -/
  rhsLt64 : p.rhsVal < 2 ^ 64
  /-- left low operand holds `p.lhsVal % 2 ^ 32` -/
  lhsLo : p.alo.eval fst₂.frame = BitVec.ofNat 32 (p.lhsVal % 2 ^ 32)
  /-- left high operand holds `p.lhsVal / 2 ^ 32` -/
  lhsHi : p.ahi.eval fst₂.frame = BitVec.ofNat 32 (p.lhsVal / 2 ^ 32)
  /-- right low operand holds `p.rhsVal % 2 ^ 32` -/
  rhsLo : p.blo.eval fst₂.frame = BitVec.ofNat 32 (p.rhsVal % 2 ^ 32)
  /-- right high operand holds `p.rhsVal / 2 ^ 32` -/
  rhsHi : p.bhi.eval fst₂.frame = BitVec.ofNat 32 (p.rhsVal / 2 ^ 32)

/-- Evaluates two 64-bit `atomWide` operands sequentially into `WidePairEval`. -/
public theorem evalWidePair {c : InvStateCtx .w32} {p : WideAtomPair}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (ok : WideAtomPairOk c p) :
    ∃ fst₂, WidePairEval c p fst₂ := by
  have hwide : Width.w32.bytes < p.ty.bytes .w32 := by
    rcases ok.ty64 with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have g1 := simGrows_atomWide ok.low₁
  have g2 := simGrows_atomWide ok.low₂
  have ev1 := Atom.evalScalar_eval ok.eval₁
  have ev2 := Atom.evalScalar_eval ok.eval₂
  obtain ⟨fst₁, w₁⟩ :=
    atomWide_word_out (query := ⟨c, p.afterLhs, p.lhs, p.lhsCode, p.alo, p.ahi, p.ty, p.lhsVal⟩) inv
      ok.low₁ ev1 hwide
  have inv₁ := (w₁.fresh.inv inv).realloc (inv.allocated.grow g1)
  obtain ⟨fst₂, w₂⟩ :=
    atomWide_word_out (query :=
      ⟨⟨c.run, c.scope, p.afterLhs, c.state, fst₁⟩, p.afterRhs, p.rhs, p.rhsCode, p.blo, p.bhi,
        p.ty, p.rhsVal⟩)
      inv₁ ok.low₂ ev2 hwide
  have aloB₁ := atomWide_below inv ev1 ok.low₁
  have halo₂ : p.alo.eval fst₂.frame = BitVec.ofNat 32 (p.lhsVal % 2 ^ 32) :=
    (w₂.fresh.toFramePreserved.eval_eq fun m hm => by
          have := aloB₁ m (by simp [hm])
          simp only [Footprint.fresh]
          omega).trans
      w₁.lo
  have hahi₂ : p.ahi.eval fst₂.frame = BitVec.ofNat 32 (p.lhsVal / 2 ^ 32) :=
    (w₂.fresh.toFramePreserved.eval_eq fun m hm => by
          have := aloB₁ m (by simp [hm])
          simp only [Footprint.fresh]
          omega).trans
      w₁.hi
  have ltx := Inv.atom_lt (c := c) (q := ⟨p.lhs, p.ty, p.lhsVal⟩) inv ev1
  have lty := Inv.atom_lt (c := c) (q := ⟨p.rhs, p.ty, p.rhsVal⟩) inv ev2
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

/-- Context for a `BinStart .w32` right after its leading tick. -/
private def BinStart.tickCtx (b : BinStart .w32) : InvStateCtx .w32 :=
  ⟨b.base.run, b.base.low.scope, b.base.low.before, b.base.state.tick,
    { b.base.flatState with cost := b.base.flatState.cost + 1 }⟩

/-- Evaluated 64-bit binary operation state after lowering both wide operands. This is data. -/
private structure WideBinEval where
  /-- binary operation context -/
  b : BinStart .w32
  /-- lowered wide operand pair -/
  p : WideAtomPair
  /-- Flat state after evaluating both operands -/
  fst₂ : Flat.State 32

/-- Proof obligations for a 64-bit binary operation after operand evaluation. This is proof-only
evidence. -/
private structure WideBinEvalOk (e : WideBinEval) : Prop where
  /-- binary operation start evidence -/
  ok : BinStartOk e.b
  /-- wide pair evaluation evidence -/
  ops : WidePairEval e.b.tickCtx e.p e.fst₂
  /-- pair scalar type matches `e.b.ty` -/
  tyEq : e.p.ty = e.b.ty
  /-- pair left value matches `e.b.lhsVal` -/
  lhsValEq : e.p.lhsVal = e.b.lhsVal
  /-- pair right value matches `e.b.rhsVal` -/
  rhsValEq : e.p.rhsVal = e.b.rhsVal

/-- Invocation parameters for `binWideCmpCode`. This is data. -/
private structure WideCmpCall where
  /-- allocator before `binWideCmpCode` -/
  allocBefore : Alloc
  /-- allocator after `binWideCmpCode` -/
  allocAfter : Alloc
  /-- destination boolean slot -/
  slot : Nat
  /-- lowered comparison statement -/
  cmp : Flat.Stmt

/-- `binWideCmpCode_reaches` produces a `BinWideCmpPost` bundle from `WideBinEvalOk`. -/
private theorem wideCmp_post {e : WideBinEval} {call : WideCmpCall} (h : WideBinEvalOk e)
    (hLe : e.p.afterRhs.nextSlot ≤ call.allocBefore.nextSlot)
    (hCmp :
      binWideCmpCode e.b.op e.b.ty call.slot e.p.alo e.p.ahi e.p.blo e.p.bhi call.allocBefore =
        .ok (call.cmp, call.allocAfter)) :
    ∃ st',
      BinWideCmpPost e.b.base.run.flat call.allocBefore call.allocAfter call.cmp call.slot e.fst₂
        e.b.val st' :=
  binWideCmpCode_reaches
    ⟨e.b.base.run.flat, call.allocBefore, call.allocAfter, call.cmp, e.b.op, e.b.ty, call.slot,
      e.p.alo, e.p.ahi, e.p.blo, e.p.bhi, e.fst₂, e.b.lhsVal, e.b.rhsVal, e.b.val⟩
    ⟨hCmp, fun m hm => Nat.lt_of_lt_of_le (h.ops.aloBelow m hm) hLe, fun m hm =>
      Nat.lt_of_lt_of_le (h.ops.ahiBelow m hm) hLe, fun m hm =>
      Nat.lt_of_lt_of_le (h.ops.bloBelow m hm) hLe, fun m hm =>
      Nat.lt_of_lt_of_le (h.ops.bhiBelow m hm) hLe, by simpa [h.lhsValEq] using h.ops.lhsLo, by
      simpa [h.lhsValEq] using h.ops.lhsHi, by simpa [h.rhsValEq] using h.ops.rhsLo, by
      simpa [h.rhsValEq] using h.ops.rhsHi, by simpa [h.lhsValEq] using h.ops.lhsLt64, by
      simpa [h.rhsValEq] using h.ops.rhsLt64, h.ok.applied, by simpa [h.tyEq] using h.ops.ty64⟩

/-- Wide comparison targeting `.slot t` directly computes the boolean result into `t`. -/
private theorem bin_wide_cmp_slot {e : WideBinEval} {t : Nat} (h : WideBinEvalOk e)
    (hRes : binResult e.b.op e.b.ty = .bool) (hDest : e.b.base.low.dest = .slot t)
    (rest :
      (do
            let cmp ← binWideCmpCode e.b.op e.b.ty t e.p.alo e.p.ahi e.p.blo e.p.bhi
            pure (seqs [.tick 1, e.p.lhsCode, e.p.rhsCode, cmp]))
          e.p.afterRhs =
        .ok (e.b.base.low.code, e.b.base.low.after)) :
    ∃ fuel,
      Finish e.b.base.run e.b.base.low.scope e.b.base.low.before e.b.base.chk.ty e.b.base.low.dest
        e.b.base.flatState (.value e.b.val e.b.base.state.tick)
        (Flat.exec e.b.base.run.flat fuel e.b.base.low.code e.b.base.flatState) := by
  obtain ⟨cmp, a', hCmpStep⟩ := simBind_ok rest
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 hCmpStep.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨st', cOut⟩ :=
    wideCmp_post (call := ⟨e.p.afterRhs, e.b.base.low.after, t, cmp⟩) h (Nat.le_refl _) hCmpStep.1
  dsimp only at cOut
  have chkTy : e.b.base.chk.ty = some (.scalar .bool) := by
    rw [← hRes]
    exact h.ok.chkTy
  rw [← lowCode]
  refine
    Before.stores (c :=
      ⟨e.b.base.run, e.b.base.low, e.b.base.chk, .bin e.b.op e.b.ty e.b.lhs e.b.rhs, e.b.base.state,
        e.b.base.flatState⟩)
      (s := ⟨e.fst₂, .scalar .bool, e.p.afterRhs, e.b.val, .seq e.p.lhsCode (.seq e.p.rhsCode cmp)⟩)
      h.ok.before
      ⟨chkTy, h.ops.fresh, h.ops.growsLhs.trans h.ops.growsRhs,
        grows_binWideCmpCode e.b.op e.b.ty t e.p.alo e.p.ahi e.p.blo e.p.bhi _ _ _ hCmpStep.1, by
        simp⟩
      fun ready => ?_
  dsimp only at ready ⊢
  rw [cOut.valEq, hDest]
  refine ⟨st', h.ops.reach cmp st' cOut.reach, st'.frame.slots t, ?_, ?_⟩
  · refine
      ⟨fun k hk => ?_, cOut.frame.dataAddr, cOut.frame.mem rfl, cOut.frame.world, by
        simpa using cOut.frame.cost⟩
    by_cases hkt : k = t
    · rw [hkt]
      simp only [Flat.Frame.set, ↓reduceIte]
    · simp only [Flat.Frame.set, hkt, ↓reduceIte,
        cOut.frame.slots k (by rintro (hk' | hk') <;> omega)]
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
private theorem bin_wide_cmp_copy {e : WideBinEval} (h : WideBinEvalOk e)
    (chkTy : e.b.base.chk.ty = some (.scalar .bool))
    (rest :
      (do
            let t ← freshSlot
            let cmp ← binWideCmpCode e.b.op e.b.ty t e.p.alo e.p.ahi e.p.blo e.p.bhi
            let cp ←
              copy e.b.base.low.scope.width (.scalar .bool) (.word (.slot t)) e.b.base.low.dest
            pure (seqs [.tick 1, e.p.lhsCode, e.p.rhsCode, cmp, cp]))
          e.p.afterRhs =
        .ok (e.b.base.low.code, e.b.base.low.after)) :
    ∃ fuel,
      Finish e.b.base.run e.b.base.low.scope e.b.base.low.before e.b.base.chk.ty e.b.base.low.dest
        e.b.base.flatState (.value e.b.val e.b.base.state.tick)
        (Flat.exec e.b.base.run.flat fuel e.b.base.low.code e.b.base.flatState) := by
  obtain ⟨cmp, a₁, hCmpStep⟩ := simBind_ok (simFresh_bind_ok rest)
  obtain ⟨cp, a₂, hCpStep⟩ := simBind_ok hCmpStep.2
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 hCpStep.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨st', cOut⟩ :=
    wideCmp_post (call :=
      ⟨{ e.p.afterRhs with nextSlot := e.p.afterRhs.nextSlot + 1 }, a₁, e.p.afterRhs.nextSlot, cmp⟩)
      h (Nat.le_succ _) hCmpStep.1
  have gCmp :=
    grows_binWideCmpCode e.b.op e.b.ty e.p.afterRhs.nextSlot e.p.alo e.p.ahi e.p.blo e.p.bhi _ _ _
      hCmpStep.1
  have gCp :=
    grows_copy e.b.base.low.scope.width (.scalar .bool) (.word (.slot e.p.afterRhs.nextSlot))
      e.b.base.low.dest _ _ _ hCpStep.1
  rw [← lowCode]
  refine
    Before.storesCharged (c :=
      ⟨e.b.base.run, e.b.base.low, e.b.base.chk, .bin e.b.op e.b.ty e.b.lhs e.b.rhs, e.b.base.state,
        e.b.base.flatState⟩)
      (s :=
      ⟨e.fst₂, .scalar .bool, e.p.afterRhs, e.b.val,
        .seq e.p.lhsCode (.seq e.p.rhsCode (.seq cmp cp))⟩)
      h.ok.before
      ⟨chkTy, h.ops.fresh, h.ops.growsLhs.trans h.ops.growsRhs,
        (Alloc.Grows.bump e.p.afterRhs 1).trans (gCmp.trans gCp), by simp⟩
      fun ready => ?_
  obtain ⟨fcmp, copyReady⟩ := wide_cmp_copyReady ready cOut
  obtain ⟨fst₃, charged, cCopy⟩ :=
    copy_stored_view
      ⟨e.b.base.run.flat, homeIn e.b.base.run e.b.base.low.scope, a₁, e.b.base.low.after,
        .scalar .bool, .scalar .bool (valNumber e.b.val), .word (.slot e.p.afterRhs.nextSlot),
        e.b.base.low.dest, cp, st'⟩
      copyReady (by simpa only [h.ok.before.inv.scopeWidth] using hCpStep.1)
  have wle : a₁.work + charged ≤ e.b.base.low.after.work := cCopy.workLe
  have gwCmp := gCmp.work
  have gw1 := h.ops.growsLhs.work
  have gw2 := h.ops.growsRhs.work
  dsimp only
  rw [cOut.valEq]
  exact
    ⟨fst₃, charged, by omega, h.ops.reach (cmp.seq cp) _ (cOut.reach.seq cCopy.reach),
      Stored.prefix fcmp ready.dest.reads cCopy.stored⟩

/-- A wide comparison on a 32-bit target simulates across all destination kinds. -/
private theorem bin_sim_wide_cmp {e : WideBinEval} (h : WideBinEvalOk e)
    (hRes : binResult e.b.op e.b.ty = .bool)
    (restCmp :
      (match e.b.base.low.dest with
          | .none => pure (seqs [.tick 1, e.p.lhsCode, e.p.rhsCode])
          | .slot t => do
            let cmp ← binWideCmpCode e.b.op e.b.ty t e.p.alo e.p.ahi e.p.blo e.p.bhi
            pure (seqs [.tick 1, e.p.lhsCode, e.p.rhsCode, cmp])
          | _ => do
            let t ← freshSlot
            let cmp ← binWideCmpCode e.b.op e.b.ty t e.p.alo e.p.ahi e.p.blo e.p.bhi
            let cp ←
              copy e.b.base.low.scope.width (.scalar .bool) (.word (.slot t)) e.b.base.low.dest
            pure (seqs [.tick 1, e.p.lhsCode, e.p.rhsCode, cmp, cp]))
          e.p.afterRhs =
        .ok (e.b.base.low.code, e.b.base.low.after)) :
    ∃ fuel,
      Finish e.b.base.run e.b.base.low.scope e.b.base.low.before e.b.base.chk.ty e.b.base.low.dest
        e.b.base.flatState (.value e.b.val e.b.base.state.tick)
        (Flat.exec e.b.base.run.flat fuel e.b.base.low.code e.b.base.flatState) := by
  have chkTy : e.b.base.chk.ty = some (.scalar .bool) := by
    rw [← hRes]
    exact h.ok.chkTy
  cases hdest : e.b.base.low.dest with
  | none =>
    simp only [hdest] at restCmp
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 restCmp
    simp only [seqs] at lowCode
    rw [← hdest, ← lowCode]
    exact
      EvalCommit.Ready.toNone (c :=
        ⟨e.b.base, .bin e.b.op e.b.ty e.b.lhs e.b.rhs, e.fst₂, e.p.afterRhs, .scalar .bool, e.b.val,
          .skip, .seq e.p.lhsCode e.p.rhsCode⟩)
        ⟨h.ok.before, chkTy, h.ops.fresh, h.ops.growsLhs.trans h.ops.growsRhs, by
          rw [← hAfter]
          exact Alloc.Grows.refl _, fun _ hr => by
          rw [hr.skip_inv]
          exact h.ops.reachPair⟩
        hdest (by simp) h.ops.reachPair
  | slot t =>
    simp only [hdest] at restCmp
    rw [← hdest]
    exact bin_wide_cmp_slot h hRes hdest restCmp
  | wide _ _
  | pair _
  | mem _ _ =>
    simp only [hdest] at restCmp
    rw [← hdest] at restCmp ⊢
    exact bin_wide_cmp_copy h chkTy restCmp

/-- Non-comparison 64-bit binary operations on 32-bit targets satisfy the `WideBuilderStep`
obligation. -/
private theorem bin_wide_makes {e : WideBinEval} {w : WideBuilderCall} (h : WideBinEvalOk e)
    (notCmp : ¬(e.b.op = .eq ∨ e.b.op = .ne ∨ e.b.op = .lt ∨ e.b.op = .le))
    (wreq :
      WideBuilderReq e.p.afterRhs
        (fun rlo rhi => binWideCode e.b.op e.b.ty rlo rhi e.p.alo e.p.ahi e.p.blo e.p.bhi) w) :
    ∃ (fst' : Flat.State 32) (charged : Nat),
      WideBuilderStep e.b.base.run.flat w.a₀ w.a₁ w.mc w.rlo w.rhi (valNumber e.b.val) e.fst₂ fst'
        charged := by
  have hLe : e.p.afterRhs.nextSlot ≤ w.a₀.nextSlot :=
    Nat.le_trans wreq.loGe (Nat.le_of_lt wreq.loLt)
  have hNot : ∀ r, e.p.afterRhs.nextSlot ≤ r → NotInWideOps r e.p.alo e.p.ahi e.p.blo e.p.bhi :=
    fun r hr =>
    ⟨fun hm => Nat.not_lt_of_ge hr (h.ops.aloBelow r hm), fun hm =>
      Nat.not_lt_of_ge hr (h.ops.ahiBelow r hm), fun hm =>
      Nat.not_lt_of_ge hr (h.ops.bloBelow r hm), fun hm =>
      Nat.not_lt_of_ge hr (h.ops.bhiBelow r hm)⟩
  obtain ⟨st', hOp⟩ :=
    binWideCode_reaches (c :=
      ⟨e.b.base.run.flat, w.a₀, w.a₁, w.mc, e.b.op, e.b.ty, w.rlo, w.rhi, e.p.alo, e.p.ahi, e.p.blo,
        e.p.bhi, e.fst₂, e.b.lhsVal, e.b.rhsVal, e.b.val⟩)
      ⟨by simpa [h.tyEq] using h.ops.ty64, wreq.lowered,
        ⟨wreq.loLt, wreq.hiLt, wreq.ne, fun m hm => Nat.lt_of_lt_of_le (h.ops.aloBelow m hm) hLe,
          fun m hm => Nat.lt_of_lt_of_le (h.ops.ahiBelow m hm) hLe, fun m hm =>
          Nat.lt_of_lt_of_le (h.ops.bloBelow m hm) hLe, fun m hm =>
          Nat.lt_of_lt_of_le (h.ops.bhiBelow m hm) hLe, hNot w.rlo wreq.loGe, hNot w.rhi wreq.hiGe,
          by simpa [h.lhsValEq] using h.ops.lhsLt64, by simpa [h.rhsValEq] using h.ops.rhsLt64, by
          simpa [h.lhsValEq] using h.ops.lhsLo, by simpa [h.lhsValEq] using h.ops.lhsHi, by
          simpa [h.rhsValEq] using h.ops.rhsLo, by simpa [h.rhsValEq] using h.ops.rhsHi⟩,
        h.ok.applied⟩
      ⟨fun heq => notCmp (.inl heq), fun heq => notCmp (.inr (.inl heq)), fun heq =>
        notCmp (.inr (.inr (.inl heq))), fun heq => notCmp (.inr (.inr (.inr heq)))⟩
  have hCost : st'.cost = e.fst₂.cost + (w.a₁.work - w.a₀.work) := hOp.frame.cost
  have hWorkLe : w.a₀.work ≤ w.a₁.work := hOp.workLe
  exact
    ⟨{ st' with cost := e.fst₂.cost }, w.a₁.work - w.a₀.work, hOp.nextLe, by omega, by
      cases st'
      dsimp only at hCost ⊢
      subst hCost
      exact hOp.reach,
      ⟨hOp.frame.slots, hOp.frame.dataAddr, hOp.frame.mem, hOp.frame.world, by simp⟩, hOp.loVal,
      hOp.hiVal⟩

/-- A non-comparison 64-bit binary operation on a 32-bit target simulates via
`ScalarCommit.toWide`. -/
private theorem bin_sim_wide_arith {e : WideBinEval} (h : WideBinEvalOk e)
    (notCmp : ¬(e.b.op = .eq ∨ e.b.op = .ne ∨ e.b.op = .lt ∨ e.b.op = .le))
    (rest :
      (do
            let code ←
              toDestWide e.b.base.low.scope.width (.scalar e.b.ty) e.b.base.low.dest fun rlo rhi =>
                  binWideCode e.b.op e.b.ty rlo rhi e.p.alo e.p.ahi e.p.blo e.p.bhi
            pure (seqs [.tick 1, e.p.lhsCode, e.p.rhsCode, code]))
          e.p.afterRhs =
        .ok (e.b.base.low.code, e.b.base.low.after)) :
    ∃ fuel,
      Finish e.b.base.run e.b.base.low.scope e.b.base.low.before e.b.base.chk.ty e.b.base.low.dest
        e.b.base.flatState (.value e.b.val e.b.base.state.tick)
        (Flat.exec e.b.base.run.flat fuel e.b.base.low.code e.b.base.flatState) := by
  have hRes : binResult e.b.op e.b.ty = e.b.ty := by
    cases hOp : e.b.op <;>
      first
      | rfl
      | exact absurd (by simp [hOp]) notCmp
  have chkTy : e.b.base.chk.ty = some (.scalar e.b.ty) := by
    rw [← hRes]
    exact h.ok.chkTy
  have vEq : e.b.val = .scalar e.b.ty (valNumber e.b.val) := by
    rw [← hRes]
    exact h.ok.valEq
  have vLt : valNumber e.b.val < e.b.ty.size .w32 := by
    rw [← hRes]
    exact h.ok.valLt
  obtain ⟨c3, m3, h3Step⟩ := simBind_ok rest
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h3Step.2
  subst hAfter
  simp only [seqs] at lowCode
  have hwide : Width.w32.bytes < e.b.ty.bytes .w32 := by
    have hty64 : e.b.ty = .u64 ∨ e.b.ty = .i64 := by simpa [h.tyEq] using h.ops.ty64
    rcases hty64 with ht | ht <;> simp [ht, Scalar.bytes, Width.bytes, Width.w32]
  rw [← lowCode]
  exact
    EvalCommit.Ready.toWide (c :=
      ⟨e.b.base, .bin e.b.op e.b.ty e.b.lhs e.b.rhs, e.fst₂, e.p.afterRhs, .scalar e.b.ty, e.b.val,
        c3, .seq e.p.lhsCode (.seq e.p.rhsCode c3)⟩)
      (t :=
      ⟨e.b.ty, _, fun rlo rhi => binWideCode e.b.op e.b.ty rlo rhi e.p.alo e.p.ahi e.p.blo e.p.bhi⟩)
      ⟨h.ok.before, chkTy, h.ops.fresh, h.ops.growsLhs.trans h.ops.growsRhs,
        grows_toDestWide (.scalar e.b.ty) e.b.base.low.dest
          (fun rlo rhi => binWideCode e.b.op e.b.ty rlo rhi e.p.alo e.p.ahi e.p.blo e.p.bhi)
          (fun rlo rhi => grows_binWideCode e.b.op e.b.ty rlo rhi e.p.alo e.p.ahi e.p.blo e.p.bhi) _
          _ _ h3Step.1,
        fun _ r => h.ops.reach c3 _ r⟩
      ⟨rfl, vEq, vLt⟩ ⟨hwide, h3Step.1⟩ fun w wreq => bin_wide_makes h notCmp wreq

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
  rw [← lowCode]
  exact
    EvalCommit.Ready.toNarrow (c :=
      ⟨b.base, .bin b.op b.ty b.lhs b.rhs, fst₂, m₂, .scalar (binResult b.op b.ty), b.val, c₃,
        .seq r1.1 (.seq r2.1 c₃)⟩)
      (t := ⟨binResult b.op b.ty, _, fun t => binCode width b.op b.ty t r1.2 r2.2⟩)
      ⟨ok.before, ok.chkTy, ops.operands.fresh,
        (simGrows_atomOperand h1Step.1).trans (simGrows_atomOperand h2Step.1),
        grows_toDest width (.scalar (binResult b.op b.ty)) b.base.low.dest _ m₂ c₃ b.base.low.after
          h3Step.1,
        fun _ r => ops.seqCont c₃ _ r⟩
      ⟨rfl, ok.valEq, ok.valLt, by
        rcases width.valid with hw | hw <;> cases b.op <;>
          simp [binResult, Scalar.bytes, Width.bytes, hw] <;>
          simpa [Scalar.bytes, Width.bytes, hw] using hsmall,
        by simpa only [ok.before.inv.scopeWidth] using h3Step.1, fun t =>
        ⟨3, by
          have hExec := exec_binCode ⟨b.base.run.flat, 0, fst₂⟩ ⟨b.op, b.ty, t, r1.2, r2.2⟩
          rw [ops.operands.first, ops.operands.second,
            binWord_correct ⟨b.op, b.ty, b.lhsVal, b.rhsVal, b.val⟩ hsmall ⟨ok.lhsLt, ok.rhsLt⟩
              ok.applied] at hExec
          exact hExec⟩⟩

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
  let p : WideAtomPair :=
    ⟨b.lhs, b.rhs, b.ty, b.lhsVal, b.rhsVal, c1, alo, ahi, m1, c2, blo, bhi, m2⟩
  obtain ⟨fst₂, opsOk⟩ :=
    evalWidePair (c := b.tickCtx) (p := p) ok.before.inv.tick
      ⟨h1Step.1, h2Step.1, ok.lhsEval, ok.rhsEval, hty64⟩
  have hEv : WideBinEvalOk ⟨b, p, fst₂⟩ := ⟨ok, opsOk, rfl, rfl, rfl⟩
  by_cases hcmp : b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le
  · have hRes : binResult b.op b.ty = .bool := by rcases hcmp with h | h | h | h <;> rw [h] <;> rfl
    have hRest := h2Step.2
    exact
      bin_sim_wide_cmp hEv hRes
        (by rcases hcmp with h | h | h | h <;> simp only [h] at hRest ⊢ <;> exact hRest)
  · have hRest := h2Step.2
    exact
      bin_sim_wide_arith hEv hcmp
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
  have ltx :=
    Inv.atom_lt (c := ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩)
      (q := ⟨lhs, ty, x⟩) inv (Atom.evalScalar_eval hBoth.lhs)
  have lty :=
    Inv.atom_lt (c := ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩)
      (q := ⟨rhs, ty, y⟩) inv (Atom.evalScalar_eval hBoth.rhs)
  obtain ⟨vEq, vLt⟩ := BinOp.apply_fits (bin := ⟨op, ty, x, y, val⟩) applied ltx lty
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

/-- Numeric result of widening a narrow scalar `x : ty` to a 64-bit `target` on 32-bit targets. -/
private def narrowToWideVal (ty target : Scalar) (x : Nat) : Nat :=
  Scalar.ofInt .w32 target (Scalar.toInt .w32 ty x)

/-- Sign-extension relation between a 32-bit signed word `x` and its 64-bit widened value `n`.
This is proof-only evidence. -/
private structure SignedExt32 (x n : Nat) : Prop where
  /-- 32-bit input fits below `2 ^ 32` -/
  xLt32 : x < 2 ^ 32
  /-- non-negative values stay `x` and negative values add `2 ^ 64 - 2 ^ 32` -/
  cases : x < 2 ^ 31 ∧ n = x ∨ 2 ^ 31 ≤ x ∧ n = 2 ^ 64 - 2 ^ 32 + x

/-- Converting a narrow scalar to a 64-bit scalar on 32-bit targets sign-extends `i32` and
zero-extends every other narrow scalar. -/
private theorem un_narrow_to_wide_val {ty target : Scalar} {x : Nat}
    (hTarget : target = .u64 ∨ target = .i64) (hNotU64 : ty ≠ .u64) (hNotI64 : ty ≠ .i64)
    (hx : x < ty.size .w32) :
    narrowToWideVal ty target x < target.size .w32 ∧
      ((ty = .i32 ∧ SignedExt32 x (narrowToWideVal ty target x)) ∨
        (ty ≠ .i32 ∧ narrowToWideVal ty target x = x ∧ x < 2 ^ 32)) := by
  have hx32 : x < 2 ^ 32 := by cases ty <;> simp_all [Scalar.size, Width.w32] <;> omega
  rcases hTarget with hT | hT <;> cases hTy : ty <;> (try exact absurd hTy hNotU64) <;>
    (try exact absurd hTy hNotI64)
  case inl.i32 | inr.i32 =>
    simp only [hTy, Scalar.size] at hx
    by_cases hlt : x < 2 ^ 31
    · have hEq : narrowToWideVal .i32 target x = x := by
        rw [hT]
        simp [narrowToWideVal, Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
          show ¬2 ^ 32 ≤ 2 * x by omega]
        omega
      exact
        ⟨by
          rw [hEq, hT]
          simp [Scalar.size]
          omega, .inl ⟨rfl, ⟨hx32, .inl ⟨hlt, hEq⟩⟩⟩⟩
    · have hEq : narrowToWideVal .i32 target x = 2 ^ 64 - 2 ^ 32 + x := by
        rw [hT]
        simp only [narrowToWideVal, Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
          show 2 ^ 32 ≤ 2 * x by omega, decide_true, Bool.true_and, ↓reduceIte]
        omega
      exact
        ⟨by
          rw [hEq, hT]
          simp [Scalar.size]
          omega, .inl ⟨rfl, ⟨hx32, .inr ⟨by omega, hEq⟩⟩⟩⟩
  all_goals
    have hEq : narrowToWideVal ty target x = x := by
      rw [hT]
      simp only [hTy, narrowToWideVal, Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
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

/-- Parameters for word-sized unary operation execution proofs (`un_reaches` and its helpers).
This is data. -/
private structure UnOpState (width : Width) where
  /-- Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- starting Flat state -/
  fst : Flat.State width.bits
  /-- lowered operand holding the input scalar -/
  opd : Flat.Operand
  /-- numeric value of the input scalar -/
  inputVal : Nat
  /-- evaluated Core result value -/
  val : Val
  /-- Core unary operator -/
  op : Core.UnOp
  /-- input scalar type -/
  ty : Scalar

/-- Proof obligations for a word-sized unary operation. This is proof-only evidence. -/
private structure UnReachesReady {width : Width} (u : UnOpState width) : Prop where
  /-- the input scalar fits in one machine word -/
  inSmall : u.ty.bytes width ≤ width.bytes
  /-- the result scalar fits in one machine word -/
  outSmall : (unResult u.op u.ty).bytes width ≤ width.bytes
  /-- the operand holds the input scalar's word -/
  opWord : u.opd.eval u.fst.frame = BitVec.ofNat width.bits (u.ty.word width u.inputVal)
  /-- the input value fits in `u.ty` -/
  xLt : u.inputVal < u.ty.size width
  /-- Core's unary operator yields `u.val` -/
  applied : u.op.apply width u.ty u.inputVal = some u.val

/-- Statement proved by `un_reaches` and its helpers. -/
private def UnReachesGoal {width : Width} (u : UnOpState width) : Prop :=
  u.val = .scalar (unResult u.op u.ty) (valNumber u.val) ∧
    valNumber u.val < (unResult u.op u.ty).size width ∧
    ∀ t,
      Reaches u.ctx (unMake width u.op u.ty u.opd t) u.fst
        { u.fst with
          frame :=
            u.fst.frame.set t
              (BitVec.ofNat width.bits ((unResult u.op u.ty).word width (valNumber u.val))) }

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

/-- Narrow `.conv` at any valid target width preserves the machine word via `.mov`. -/
private theorem un_reaches_conv {width : Width} {u : UnOpState width} {target : Scalar}
    (ready : UnReachesReady u) (hOp : u.op = .conv target) : UnReachesGoal u := by
  have hApp := ready.applied
  have outS := ready.outSmall
  rw [hOp] at hApp outS
  obtain ⟨y, cw⟩ := Core.UnOp.conv_word hApp ready.xLt
  have hWordEq : target.word width y = u.ty.word width u.inputVal := by
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl
    · have inS := ready.inSmall
      have hx := ready.xLt
      have hy := cw.lt
      have hx32 : u.inputVal < 2 ^ 32 := by
        cases hTy : u.ty <;> simp_all [Scalar.bytes, Width.bytes, Scalar.size] <;> omega
      have hy32 : y < 2 ^ 32 := by
        cases target <;> simp_all [unResult, Scalar.bytes, Width.bytes, Scalar.size] <;> omega
      have wy := cw.word
      have hyx : y = u.inputVal := by
        rcases word_w64_of_lt32 target y hy32 with h1 | ⟨rfl, _, h1b⟩ <;>
          rcases word_w64_of_lt32 u.ty u.inputVal hx32 with h2 | ⟨hTyI32, _, h2b⟩ <;>
          omega
      simp only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq, hyx]
    · exact cw.word
  refine
    ⟨by simp [hOp, unResult, cw.eq, valNumber], by
      simpa [hOp, unResult, cw.eq, valNumber] using cw.lt, fun t => ?_⟩
  simp only [hOp, unMake, unResult, cw.eq, valNumber, hWordEq]
  rw [← ready.opWord]
  exact Reaches.mov _ t u.opd

/-- Word-sized `not`, `toU8`, `toU8W`, `toUsize`, and `toU64` when the input scalar word equals its
raw value (`u.ty.word width u.inputVal = u.inputVal`). -/
private theorem un_reaches_basic {width : Width} {u : UnOpState width} (ready : UnReachesReady u)
    (hNoConv : ∀ t, u.op ≠ .conv t) (hNoConvW : ∀ t, u.op ≠ .convW t)
    (hNotI32 : width.bits = 64 → u.ty ≠ .i32) : UnReachesGoal u := by
  have inSmall := ready.inSmall
  have outSmall := ready.outSmall
  have hx := ready.xLt
  have h := ready.applied
  have ha : u.opd.eval u.fst.frame = BitVec.ofNat width.bits u.inputVal := by
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl
    · simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
    · have hne := hNotI32 rfl
      cases hTy : u.ty <;>
        first
        | exact absurd hTy hne
        | simpa [hTy, Scalar.word] using ready.opWord
  have eBool :
    u.inputVal < 2 →
      BitVec.ofNat width.bits u.inputVal ^^^ BitVec.ofNat width.bits 1 =
        BitVec.ofNat width.bits (1 - u.inputVal) :=
    fun lt => by rcases (show u.inputVal = 0 ∨ u.inputVal = 1 by omega) with h0 | h0 <;> simp [h0]
  cases hOp : u.op with
  | conv t => exact absurd hOp (hNoConv t)
  | convW t => exact absurd hOp (hNoConvW t)
  | not
  | toU64
  | toU8
  | toU8W
  | toUsize =>
    rw [hOp] at outSmall h
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl <;> cases hTy : u.ty
    all_goals try exact absurd hTy (hNotI32 rfl)
    all_goals try simp [hTy, unResult, Scalar.bytes, Width.bytes] at inSmall outSmall
    all_goals simp only [hTy, Core.UnOp.apply, reduceCtorEq] at h
    all_goals try split at h
    all_goals try simp only [reduceCtorEq] at h
    all_goals
      have hvEq : u.val = _ := (Option.some.inj h).symm
      refine
        ⟨by simp [hvEq, hOp, hTy, unResult, valNumber], by
          simp only [hvEq, hOp, hTy, unResult, valNumber, Scalar.size] at hx ⊢
          try simp only [Width.max] at *
          omega, fun t => by
          simp only [hvEq, hOp, hTy, unResult, valNumber, unMake]
          try simp only [show ∀ s n, Scalar.word ⟨32, .inl rfl⟩ s n = n from word_w32_eq]
          try simp only [Scalar.word]
          simp only [hTy, Scalar.size] at hx
          first
          | ( rw [← ha]
              exact Reaches.mov _ t u.opd)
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
                  | ( refine mask_ofNat u.inputVal 8 ?_
                      decide))⟩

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
private theorem un_reaches_w32_convW {u : UnOpState ⟨32, .inl rfl⟩} {target : Scalar}
    (ready : UnReachesReady u) (hOp : u.op = .convW target) : UnReachesGoal u := by
  have inSmall := ready.inSmall
  have outSmall := ready.outSmall
  have hApp := ready.applied
  rw [hOp] at outSmall hApp
  have hx := ready.xLt
  have wl : u.inputVal < 2 ^ 32 := by
    cases hTy : u.ty <;> simp_all [Scalar.bytes, Width.bytes, Scalar.size] <;> omega
  have ht := convW_hasWrap hApp
  have hvEq := Core.UnOp.convW_number hApp
  have hmod32 : Scalar.word .w64 u.ty u.inputVal % 2 ^ 32 = u.inputVal := by
    rw [word_w64_mod32, Nat.mod_eq_of_lt wl]
  have ha' : u.opd.eval u.fst.frame = BitVec.ofNat 32 u.inputVal := by
    simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
  cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
    try (simp [unResult, Scalar.bytes, Width.bytes] at outSmall)
  · refine
      ⟨by simp [hOp, hvEq, unResult, valNumber], by
        simp only [hOp, hvEq, unResult, valNumber, Scalar.size]
        exact Nat.mod_lt _ (by decide), fun t => ?_⟩
    simp only [hOp, hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 1 < 4 by decide, ↓reduceIte, Bool.false_eq_true,
      show ∀ n, Scalar.word ⟨32, .inl rfl⟩ .u8 n = n from fun _ => rfl]
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
    simp only [Operand.eval_imm, ha', Flat.BinOp.eval]
    rw [← Nat.mod_mod_of_dvd (Scalar.word Width.w64 u.ty u.inputVal) (by decide : 2 ^ 8 ∣ 2 ^ 32),
      hmod32]
    exact mask_ofNat (w := 32) u.inputVal 8 (by decide)
  all_goals
    refine
      ⟨by simp [hOp, hvEq, unResult, valNumber], by
        simp [hOp, hvEq, unResult, valNumber, Scalar.size, hmod32, wl], fun t => ?_⟩
    simp only [hOp, hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      hmod32, show ¬4 < 4 by decide, ↓reduceIte,
      show ∀ s n, Scalar.word ⟨32, .inl rfl⟩ s n = n from word_w32_eq]
    rw [← ha']
    exact Reaches.mov _ t u.opd

/-- Wrapping conversions `.convW` on 64-bit targets satisfy `UnReachesGoal`. -/
private theorem un_reaches_w64_convW {u : UnOpState ⟨64, .inr rfl⟩} {target : Scalar}
    (ready : UnReachesReady u) (hOp : u.op = .convW target) : UnReachesGoal u := by
  have hApp := ready.applied
  rw [hOp] at hApp
  have ha : u.opd.eval u.fst.frame = BitVec.ofNat 64 (u.ty.word .w64 u.inputVal) := ready.opWord
  have wl : u.ty.word .w64 u.inputVal < 2 ^ 64 := Scalar.word_lt ready.xLt
  have ht := convW_hasWrap hApp
  have hvEq := Core.UnOp.convW_number hApp
  cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
    refine
      ⟨by simp [hOp, hvEq, unResult, valNumber], by
        simp [hOp, hvEq, unResult, valNumber, Scalar.size]
        exact Nat.mod_lt _ (by decide), fun t => ?_⟩
  case u64 |
    i64 =>
    simp only [hOp, hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      show ¬8 < 8 by decide, ↓reduceIte, Nat.mod_eq_of_lt wl]
    rw [Scalar.word_of_ne _ (by decide), ← ha]
    exact Reaches.mov _ t u.opd
  case u8 |
    u32 =>
    simp only [hOp, hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 1 < 8 by decide, show 4 < 8 by decide, ↓reduceIte, Bool.false_eq_true]
    rw [Scalar.word_of_ne _ (by decide)]
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
    simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
    first
    | exact mask_ofNat (w := 64) _ 8 (by omega)
    | exact mask_ofNat (w := 64) _ 32 (by omega)
  case
    i32 =>
    simp only [hOp, hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 4 < 8 by decide, ↓reduceIte]
    refine (Reaches.mov (ctx := u.ctx) u.fst t u.opd).seq ⟨2, ?_⟩
    have mod32 : u.ty.word .w64 u.inputVal % 2 ^ 32 = u.inputVal % 2 ^ 32 :=
      word_w64_mod32 u.ty u.inputVal
    rw [exec_canonOf_word (width := ⟨64, .inr rfl⟩) ⟨u.ctx, 0, _⟩ .i32 t (n := u.inputVal % 2 ^ 32)
        (by simp [ha, Scalar.bytes, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), mod32])]
    simp [Frame.set_set, mod32]

/-- Unary operations other than `conv` and `convW` on `i32` for 64-bit targets satisfy
`UnReachesGoal`. -/
private theorem un_reaches_w64_i32 {u : UnOpState ⟨64, .inr rfl⟩} (ready : UnReachesReady u)
    (hTy : u.ty = .i32) (hNoConv : ∀ t, u.op ≠ .conv t) (hNoConvW : ∀ t, u.op ≠ .convW t) :
    UnReachesGoal u := by
  have ha : u.opd.eval u.fst.frame = BitVec.ofNat 64 (Scalar.word .w64 .i32 u.inputVal) := by
    simpa [hTy, show (⟨64, .inr rfl⟩ : Width) = .w64 from rfl] using ready.opWord
  have hx : u.inputVal < 2 ^ 32 := by simpa [hTy, Scalar.size] using ready.xLt
  have h := ready.applied
  rw [hTy] at h
  cases hOp : u.op with
  | conv t => exact absurd hOp (hNoConv t)
  | convW t => exact absurd hOp (hNoConvW t)
  | not
  | toU64
  | toUsize
  | toU8W
  | toU8 =>
    rw [hOp] at h
    simp only [Core.UnOp.apply] at h
    (try split at h) <;> (try simp only [reduceCtorEq] at h)
    have hvEq : u.val = _ := (Option.some.inj h).symm
    refine
      ⟨by simp [hvEq, hOp, hTy, unResult, valNumber], by
        simp [hvEq, hOp, hTy, valNumber, unResult, Scalar.size]
        omega, fun t => ?_⟩
    simp only [hvEq, hOp, hTy, unMake, unResult, valNumber, ↓reduceIte]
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
      simpa [ha, Scalar.word, show u.inputVal < 2 ^ 31 by omega] using
        Reaches.mov (ctx := u.ctx) u.fst t u.opd

/-- A unary operation of its type gives a scalar of its result type, whose word its code computes
from the operand's word. -/
private theorem un_reaches {width : Width} {u : UnOpState width} (ready : UnReachesReady u) :
    UnReachesGoal u := by
  cases hOp : u.op with
  | conv target => exact un_reaches_conv ready hOp
  | convW target =>
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl
    · exact un_reaches_w32_convW ready hOp
    · exact un_reaches_w64_convW ready hOp
  | not
  | toU64
  | toU8
  | toU8W
  | toUsize =>
    rcases width with ⟨wb, valid⟩
    rcases valid with rfl | rfl
    · exact un_reaches_basic ready (by simp [hOp]) (by simp [hOp]) (fun h => by cases h)
    · cases hTy : u.ty with
      | i32 => exact un_reaches_w64_i32 ready hTy (by simp [hOp]) (by simp [hOp])
      | u8
      | u32
      | u64
      | i64
      | usize
      | bool =>
        exact un_reaches_basic ready (by simp [hOp]) (by simp [hOp]) (fun _ => by simp [hTy])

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
    ∀ w,
      WideBuilderReq mid builder w →
        ∃ fst' charged,
          WideBuilderStep u.base.run.flat w.a₀ w.a₁ w.mc w.rlo w.rhi n fst₁ fst' charged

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

/-- Context for lifting a pure two-limb builder into `WideBuilderStep`. This is data. -/
private structure PureWideCtx where
  /-- Flat execution context -/
  ctx : Flat.Ctx 32
  /-- starting Flat state -/
  fst₁ : Flat.State 32
  /-- builder call parameters -/
  w : WideBuilderCall
  /-- pure statement returned by the builder -/
  code : Flat.Stmt
  /-- expected 64-bit output value -/
  n : Nat

/-- Pure two-limb builder proof obligations for `wideBuilder_pure`. This is proof-only evidence. -/
private structure PureWideStep (p : PureWideCtx) : Prop where
  /-- `p.code` is accepted by `isPure` -/
  pure : isPure p.code = true
  /-- `p.code` writes only `p.w.rlo` and `p.w.rhi` -/
  writes : ∀ d ∈ pureWrites p.code, d = p.w.rlo ∨ d = p.w.rhi
  /-- low result slot holds `p.n % 2 ^ 32` -/
  lo : (runPure p.fst₁.frame p.code).slots p.w.rlo = BitVec.ofNat 32 (p.n % 2 ^ 32)
  /-- high result slot holds `p.n / 2 ^ 32` -/
  hi : (runPure p.fst₁.frame p.code).slots p.w.rhi = BitVec.ofNat 32 (p.n / 2 ^ 32)

/-- Lifts a pure builder returning `p.code` into `WideBuilderStep`. -/
private theorem wideBuilder_pure {p : PureWideCtx}
    (hmc : (pure p.code : M Flat.Stmt) p.w.a₀ = .ok (p.w.mc, p.w.a₁)) (hStep : PureWideStep p) :
    ∃ fst' charged,
      WideBuilderStep (width := .w32) p.ctx p.w.a₀ p.w.a₁ p.w.mc p.w.rlo p.w.rhi p.n p.fst₁ fst'
        charged := by
  obtain ⟨hMc, hA⟩ := M.pure_ok.1 hmc
  rw [← hMc, ← hA]
  exact
    ⟨_, 0, Nat.le_refl _, Nat.le_refl _, Reaches.of_isPure hStep.pure,
      FramePreserved.of_isPure hStep.pure fun d hd => by
        have := hStep.writes d hd
        simp only [Footprint.pair]
        omega,
      hStep.lo, hStep.hi⟩

/-- Evaluated 64-bit operand data for wide-to-wide unary operations. This is data. -/
private structure WideUnIn where
  /-- allocator after `atomWide` -/
  mid : Alloc
  /-- lowered wide operand statement -/
  wideCode : Flat.Stmt
  /-- low 32-bit operand -/
  alo : Flat.Operand
  /-- high 32-bit operand -/
  ahi : Flat.Operand
  /-- Flat state after evaluating the wide operand -/
  fst₁ : Flat.State 32

/-- Evaluation evidence for `WideUnIn`. This is proof-only evidence. -/
private structure WideUnIn.Ok (u : UnSimCtx .w32) (inp : WideUnIn) : Prop where
  /-- `atomWide` lowered `u.arg` -/
  low :
    atomWide u.base.low.scope u.arg u.base.low.before =
      .ok ((inp.wideCode, inp.alo, inp.ahi), inp.mid)
  /-- lowered wide operand evaluates to `u.inputVal` -/
  eval :
    WideEvalOut u.base.run u.base.low.before inp.wideCode inp.alo inp.ahi u.inputVal
      { u.base.flatState with cost := u.base.flatState.cost + 1 } inp.fst₁

/-- Case analysis for wide-to-wide unary operations on 32-bit targets. -/
private theorem un_ww_opCase {u : UnSimCtx .w32} {inp : WideUnIn} (ready : UnSimReady u)
    (hIn : Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32) (hAtom : inp.Ok u) :
    ∃ n, WideUnCaseOut u inp.mid (unWwBuilder u.op inp.alo inp.ahi) inp.fst₁ n := by
  have hty64 := (width_w32_of_wide hIn).2
  have hout64 := (width_w32_of_wide hOut).2
  have lx64 : u.inputVal < 2 ^ 64 := by
    have lx := ready.argLt
    rcases hty64 with h | h <;> simpa [h, Scalar.size] using lx
  have hAhiBelow : ∀ m ∈ operandSlots inp.ahi, m < inp.mid.nextSlot := fun m hm =>
    atomWide_below ready.before.inv.tick ready.argEval hAtom.low m (by simp [hm])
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
        fun w wreq =>
        wideBuilder_pure (p := ⟨u.base.run.flat, inp.fst₁, w, _, 2 ^ 64 - 1 - u.inputVal⟩)
          (by simpa [hNot, unWwBuilder] using wreq.lowered)
          ⟨rfl, fun d hd => by
            simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
            omega, ?_, ?_⟩⟩
    all_goals
      dsimp only [runPure, seqs]
      simp only [Frame.set_slots, wreq.ne, ↓reduceIte, Flat.BinOp.eval, Operand.eval_imm,
        operand_eval_set_ge hAhiBelow wreq.loGe, hAtom.eval.lo, hAtom.eval.hi]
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
        simpa [hNot] using (un_ww_id_val ready hty64 hout64 hNot).2, fun w wreq =>
        wideBuilder_pure (p := ⟨u.base.run.flat, inp.fst₁, w, _, u.inputVal⟩)
          (by
            have hmc := wreq.lowered
            cases hOp : u.op <;>
              first
              | exact absurd hOp hNot
              | simpa [hOp, unWwBuilder] using hmc)
          ⟨rfl, fun d hd => by
            simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
            omega, by simp [runPure, seqs, Frame.set_slots, wreq.ne, hAtom.eval.lo], by
            simp [runPure, seqs, Frame.set_slots, operand_eval_set_ge hAhiBelow wreq.loGe,
              hAtom.eval.hi]⟩⟩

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

/-- Inputs for wide-to-narrow unary operation case analysis on 32-bit targets. This is data. -/
private structure UnWnInput where
  /-- unary operation context -/
  u : UnSimCtx .w32
  /-- low 32-bit limb operand -/
  alo : Flat.Operand
  /-- Flat state after evaluating the wide operand -/
  fst₁ : Flat.State 32

/-- Proof obligations for wide-to-narrow unary operation case analysis. This is proof-only
evidence. -/
private structure UnWnReady (inp : UnWnInput) : Prop where
  /-- unary operation start obligations -/
  ready : UnSimReady inp.u
  /-- input scalar is 64-bit -/
  inWide : Width.w32.bytes < inp.u.ty.bytes .w32
  /-- output scalar fits in 32 bits -/
  outNarrow : ¬Width.w32.bytes < (unResult inp.u.op inp.u.ty).bytes .w32
  /-- low operand holds `inp.u.inputVal % 2 ^ 32` -/
  halo : inp.alo.eval inp.fst₁.frame = BitVec.ofNat 32 (inp.u.inputVal % 2 ^ 32)

/-- Wide-to-narrow `.conv` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_conv {inp : UnWnInput} {target : Scalar} (h : UnWnReady inp)
    (hOp : inp.u.op = .conv target) : ∃ n, UnWnCaseOut inp.u inp.alo inp.fst₁ n := by
  have hty64 := (width_w32_of_wide h.inWide).2
  have hOut := h.outNarrow
  have applied := h.ready.applied
  rw [hOp] at hOut applied
  have lx64 : inp.u.inputVal < 2 ^ 64 := by
    have lx := h.ready.argLt
    rcases hty64 with ht | ht <;> simpa [ht, Scalar.size] using lx
  cases target with
  | u64
  | i64 => simp [unResult, Scalar.bytes, Width.bytes, Width.w32] at hOut
  | u8
  | u32
  | usize
  | i32
  | bool =>
    rcases hty64 with ht | ht <;>
      ( rw [ht] at applied
        simp only [Core.UnOp.apply, Scalar.fits, Scalar.toInt, Scalar.size, Scalar.minInt,
          Scalar.maxInt, Scalar.ofInt, Scalar.signed, bne_iff_ne, Bool.and_eq_true,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at applied
        (try split at applied) <;> (try split at applied) <;>
          (try simp only [reduceCtorEq] at applied))
    all_goals
      refine
        ⟨_, by simpa [hOp, unResult] using (Option.some.inj applied).symm, by
          simp [hOp, unResult, Scalar.size, Width.w32]
          omega, fun t => ?_⟩
      simp only [hOp, unWnMake, unResult, word_w32_eq]
      refine
        reaches_mov_of
          (by
            erw [h.halo]
            congr 1
            try simp only [← Int.ofNat_emod, Int.toNat_natCast]
            try ((try split) <;> omega))

/-- Wide-to-narrow `.convW` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_convW {inp : UnWnInput} {target : Scalar} (h : UnWnReady inp)
    (hOp : inp.u.op = .convW target) : ∃ n, UnWnCaseOut inp.u inp.alo inp.fst₁ n := by
  have hty64 := (width_w32_of_wide h.inWide).2
  have hOut := h.outNarrow
  have applied := h.ready.applied
  rw [hOp] at hOut applied
  have lx64 : inp.u.inputVal < 2 ^ 64 := by
    have lx := h.ready.argLt
    rcases hty64 with ht | ht <;> simpa [ht, Scalar.size] using lx
  cases target with
  | u64
  | i64 => simp [unResult, Scalar.bytes, Width.bytes, Width.w32] at hOut
  | bool
  | usize => simp [Core.UnOp.apply, Scalar.hasWrap] at applied
  | u8
  | u32
  | i32 =>
    rcases hty64 with ht | ht <;>
      ( rw [ht] at applied
        simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, ↓reduceIte, Scalar.toInt,
          Scalar.size, Scalar.ofInt, Scalar.signed, Option.some.injEq] at applied)
    all_goals
      refine
        ⟨_, by simpa [hOp, unResult] using applied.symm, by
          simp [hOp, unResult, Scalar.size]
          first
          | exact Nat.mod_lt _ (by decide)
          | exact Int.toNat_lt (by omega)
          | omega,
          fun t => ?_⟩
      first
      | ( simp only [hOp, unWnMake, unResult, word_w32_eq, Scalar.bytes, Scalar.size, Scalar.signed]
          refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
          simp only [Operand.eval_imm]
          erw [mask_lo_255 h.halo]
          congr 1
          try simp only [Bool.true_and]
          try (split <;> omega))
      | ( simp only [hOp, unWnMake, unResult, Scalar.bytes, show ¬4 < 4 by decide, ↓reduceIte,
            word_w32_eq]
          exact
            reaches_mov_of
              (by
                erw [h.halo]
                congr 1
                try simp only [← Int.ofNat_emod, Int.toNat_natCast]
                try ((try split) <;> omega)))

/-- Case analysis for wide-to-narrow unary operations on 32-bit targets. -/
private theorem un_wn_opCase {inp : UnWnInput} (h : UnWnReady inp) :
    ∃ n, UnWnCaseOut inp.u inp.alo inp.fst₁ n := by
  have hty64 := (width_w32_of_wide h.inWide).2
  have hOut := h.outNarrow
  have applied := h.ready.applied
  cases hOp : inp.u.op with
  | conv target => exact un_wn_conv h hOp
  | convW target => exact un_wn_convW h hOp
  | toU8
  | toUsize =>
    rw [hOp] at applied
    rcases hty64 with ht | ht <;>
      ( rw [ht] at applied
        simp only [Core.UnOp.apply] at applied
        split at applied <;> (try simp only [reduceCtorEq] at applied))
    all_goals
      rename_i hfit
      have hlt32 : inp.u.inputVal < 2 ^ 32 := by
        try simp only [Width.max, Width.w32] at hfit
        omega
      refine
        ⟨inp.u.inputVal, by simpa [hOp, unResult] using (Option.some.inj applied).symm, by
          try simp only [Width.max, Width.w32] at hfit
          simp only [hOp, unResult, Scalar.size, Width.w32]
          omega, fun t => ?_⟩
      have halo := h.halo
      rw [Nat.mod_eq_of_lt hlt32] at halo
      simpa [hOp, unWnMake, unResult, word_w32_eq, Width.w32] using reaches_mov_of halo
  | toU8W =>
    rw [hOp] at applied
    rcases hty64 with ht | ht <;>
      ( rw [ht] at applied
        simp only [Core.UnOp.apply, Option.some.injEq] at applied)
    all_goals
      refine
        ⟨inp.u.inputVal % 256, by simpa [hOp, unResult] using applied.symm, by
          simpa [hOp, unResult, Scalar.size] using Nat.mod_lt inp.u.inputVal (by decide : 0 < 256),
          fun t => ?_⟩
      simp only [hOp, unWnMake, unResult, word_w32_eq]
      refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
      simp only [Operand.eval_imm]
      exact mask_lo_255 (x := inp.u.inputVal) h.halo
  | not =>
    rw [hOp] at hOut
    rcases hty64 with ht | ht <;> simp [ht, unResult, Scalar.bytes, Width.bytes, Width.w32] at hOut
  | toU64 =>
    rw [hOp] at hOut
    simp [unResult, Scalar.bytes, Width.bytes, Width.w32] at hOut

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
    obtain ⟨n, hCase⟩ :=
      un_ww_opCase (inp := ⟨mid, wideCode, alo, ahi, fst₁⟩) ready hIn hOut ⟨hWideStep.1, wAtom⟩
    have gBuilder : ∀ rlo rhi, Grows (unWwBuilder u.op alo ahi rlo rhi) := fun _ _ => by
      cases u.op <;> exact grows_pure _
    rw [lowCode]
    exact
      EvalCommit.Ready.toWide (c :=
        ⟨u.base, .un u.op u.ty u.arg, fst₁, mid, .scalar (unResult u.op u.ty), u.val, c₂,
          .seq wideCode c₂⟩)
        (t := ⟨unResult u.op u.ty, n, unWwBuilder u.op alo ahi⟩)
        ⟨ready.before, ready.chkTy, wAtom.fresh, simGrows_atomWide hWideStep.1,
          grows_toDestWide (.scalar (unResult u.op u.ty)) u.base.low.dest (unWwBuilder u.op alo ahi)
            gBuilder mid c₂ u.base.low.after h2Ok,
          fun _ r => wAtom.reach.seq r⟩
        ⟨rfl, hCase.valEq, hCase.nLt⟩ ⟨hOut, by simpa only [hScopeW] using h2Ok⟩ hCase.makes
  · obtain ⟨c₂, h2Ok, lowCode⟩ :=
      lowerUn_tail_ok (d :=
        toDest .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unWnMake u.op alo))
        (by
          cases hOp : u.op <;> simp only [hOp, unResult] at hOut rest <;>
            simp only [hOut, ↓reduceIte] at rest <;>
            exact rest)
    obtain ⟨n, hCase⟩ :=
      un_wn_opCase (inp := ⟨u, alo, fst₁⟩) ⟨ready, hIn, hOut, by simpa [Width.w32] using wAtom.lo⟩
    rw [lowCode]
    exact
      EvalCommit.Ready.toNarrow (c :=
        ⟨u.base, .un u.op u.ty u.arg, fst₁, mid, .scalar (unResult u.op u.ty), u.val, c₂,
          .seq wideCode c₂⟩)
        (t := ⟨unResult u.op u.ty, n, unWnMake u.op alo⟩)
        ⟨ready.before, ready.chkTy, wAtom.fresh, simGrows_atomWide hWideStep.1,
          grows_toDest .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unWnMake u.op alo) _ _ _
            h2Ok,
          fun _ r => wAtom.reach.seq r⟩
        ⟨rfl, hCase.valEq, hCase.valLt, Nat.le_of_not_lt hOut, by simpa only [hScopeW] using h2Ok,
          hCase.makes⟩

/-- Builder passed to `toDestWide` for a narrow-to-wide unary operation on a 32-bit target. -/
private def unNwBuilder (op : Core.UnOp) (ty : Scalar) (a : Flat.Operand) (rlo rhi : Nat) :
    M Flat.Stmt :=
  match op with
  | .toU64 => pure (seqs [.mov rlo a, .mov rhi (.imm 0)])
  | _ =>
    if ty == .i32 then pure (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)])
    else pure (seqs [.mov rlo a, .mov rhi (.imm 0)])

/-- Arithmetic right shift by 31 yields the high 32-bit word of a sign-extended 32-bit value. -/
private theorem sar31_high_word {x n : Nat} (hSigned : SignedExt32 x n) :
    BitVec.sshiftRight (BitVec.ofNat 32 x) 31 = BitVec.ofNat 32 (n / 2 ^ 32) := by
  have hxLt := hSigned.xLt32
  apply BitVec.eq_of_toNat_eq
  rcases hSigned.cases with ⟨hlt, hn⟩ | ⟨hge, hn⟩ <;> rw [hn]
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

/-- Evaluated 32-bit operand data for narrow-to-wide unary operations. This is data. -/
private structure NarrowUnIn where
  /-- unary operation context -/
  u : UnSimCtx .w32
  /-- allocator after `atomOperand` -/
  mid : Alloc
  /-- lowered operand statement -/
  opCode : Flat.Stmt
  /-- lowered 32-bit operand -/
  a : Flat.Operand
  /-- Flat state after evaluating the operand -/
  fst₁ : Flat.State 32

/-- Evaluation evidence for `NarrowUnIn`. This is proof-only evidence. -/
private structure NarrowUnIn.Ok (inp : NarrowUnIn) : Prop where
  /-- `atomOperand` lowered `inp.u.arg` -/
  low :
    atomOperand inp.u.base.low.scope inp.u.arg inp.u.base.low.before =
      .ok ((inp.opCode, inp.a), inp.mid)
  /-- lowered operand holds `inp.u.inputVal` -/
  word : inp.a.eval inp.fst₁.frame = BitVec.ofNat 32 inp.u.inputVal
  /-- any slot referenced by `inp.a` lies below `inp.mid.nextSlot` -/
  below : ∀ m ∈ operandSlots inp.a, m < inp.mid.nextSlot

/-- Zero-extending a 32-bit operand `inp.a` into `(w.rlo, w.rhi)` satisfies `WideBuilderStep`. -/
private theorem un_nw_zero_step {inp : NarrowUnIn} {w : WideBuilderCall}
    (lx32 : inp.u.inputVal < 2 ^ 32)
    (hWord : inp.a.eval inp.fst₁.frame = BitVec.ofNat 32 inp.u.inputVal) (hrNe : w.rlo ≠ w.rhi)
    (hmc :
      (pure (seqs [.mov w.rlo inp.a, .mov w.rhi (.imm 0)]) : M Flat.Stmt) w.a₀ = .ok (w.mc, w.a₁)) :
    ∃ fst' charged,
      WideBuilderStep inp.u.base.run.flat w.a₀ w.a₁ w.mc w.rlo w.rhi inp.u.inputVal inp.fst₁ fst'
        charged :=
  wideBuilder_pure (p := ⟨inp.u.base.run.flat, inp.fst₁, w, _, inp.u.inputVal⟩) hmc
    ⟨rfl, fun d hd => by
      simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
      omega, by simp [runPure, seqs, Frame.set_slots, hrNe, Nat.mod_eq_of_lt lx32, hWord], by
      simp [runPure, seqs, Frame.set_slots, Operand.eval_imm, Nat.div_eq_of_lt lx32]⟩

/-- Sign-extending a 32-bit operand `inp.a` into `(w.rlo, w.rhi)` via `sar 31` satisfies
`WideBuilderStep`. -/
private theorem un_nw_sign_step {inp : NarrowUnIn} {w : WideBuilderCall} {n : Nat}
    (hSigned : SignedExt32 inp.u.inputVal n) (hAtom : inp.Ok)
    (wreq :
      WideBuilderReq inp.mid
        (fun rlo rhi => pure (seqs [.mov rlo inp.a, .bin rhi .sar inp.a (.imm 31)])) w) :
    ∃ fst' charged,
      WideBuilderStep inp.u.base.run.flat w.a₀ w.a₁ w.mc w.rlo w.rhi n inp.fst₁ fst' charged := by
  have hnmod : n % 2 ^ 32 = inp.u.inputVal := by
    have hx32 := hSigned.xLt32
    rcases hSigned.cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  exact
    wideBuilder_pure (p := ⟨inp.u.base.run.flat, inp.fst₁, w, _, n⟩) wreq.lowered
      ⟨rfl, fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega, by simp [runPure, seqs, Frame.set_slots, wreq.ne, hnmod, hAtom.word], by
        dsimp only [runPure, seqs]
        simp only [Frame.set_slots, ↓reduceIte, Operand.eval_imm,
          operand_eval_set_ge hAtom.below wreq.loGe, hAtom.word, Flat.BinOp.eval]
        exact sar31_high_word hSigned⟩

/-- Case analysis for narrow-to-wide unary operations on 32-bit targets. -/
private theorem un_nw_opCase {inp : NarrowUnIn} (ready : UnSimReady inp.u)
    (hIn : ¬Width.w32.bytes < inp.u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult inp.u.op inp.u.ty).bytes .w32) (hAtom : inp.Ok) :
    ∃ n, WideUnCaseOut inp.u inp.mid (unNwBuilder inp.u.op inp.u.ty inp.a) inp.fst₁ n := by
  have hSmall : inp.u.ty ≠ .u64 ∧ inp.u.ty ≠ .i64 ∧ inp.u.inputVal < 2 ^ 32 := by
    have lx := ready.argLt
    cases hTy : inp.u.ty <;> simp_all [Scalar.bytes, Width.bytes, Scalar.size, Width.w32] <;> omega
  have hout64 := (width_w32_of_wide hOut).2
  have applied := ready.applied
  cases hOp : inp.u.op with
  | conv target
  | convW target =>
    rw [hOp] at applied hout64
    simp only [unResult] at hout64
    have hv : inp.u.val = .scalar target (narrowToWideVal inp.u.ty target inp.u.inputVal) := by
      simp only [Core.UnOp.apply] at applied
      split at applied <;> (try cases applied)
      exact (Option.some.inj applied).symm
    obtain ⟨nLt, hCases⟩ := un_narrow_to_wide_val hout64 hSmall.1 hSmall.2.1 ready.argLt
    refine
      ⟨_, by simpa [hOp, unResult] using hv, by simpa [hOp, unResult] using nLt, fun w wreq => ?_⟩
    rcases hCases with ⟨hI32, hSigned⟩ | ⟨hne, hEq, _⟩
    · exact
        un_nw_sign_step hSigned hAtom
          ⟨wreq.loGe, wreq.hiGe, wreq.loLt, wreq.hiLt, wreq.ne, by
            simpa [hOp, unNwBuilder, hI32] using wreq.lowered⟩
    · rw [hEq]
      exact
        un_nw_zero_step hSmall.2.2 hAtom.word wreq.ne
          (by simpa [hOp, unNwBuilder, hne] using wreq.lowered)
  | toU64 =>
    rw [hOp] at applied
    cases hTy : inp.u.ty <;>
      first
      | exact absurd hTy hSmall.1
      | exact absurd hTy hSmall.2.1
      | ( simp only [Core.UnOp.apply, Option.some.injEq] at applied
          exact
            ⟨inp.u.inputVal, by simpa [hOp, unResult] using applied.symm, by
              simp [hOp, unResult, Scalar.size]
              omega, fun w wreq =>
              un_nw_zero_step hSmall.2.2 hAtom.word wreq.ne
                (by simpa [hOp, unNwBuilder] using wreq.lowered)⟩)
  | not
  | toU8
  | toU8W
  | toUsize =>
    rw [hOp] at hout64
    rcases hout64 with h | h <;> simp [unResult, hSmall.1, hSmall.2.1] at h

/-- `unNwBuilder` always grows the allocator monotonically. -/
private theorem grows_unNwBuilder (op : Core.UnOp) (ty : Scalar) (a : Flat.Operand)
    (rlo rhi : Nat) : Grows (unNwBuilder op ty a rlo rhi) := by
  cases op <;>
    first
    | exact grows_pure _
    | (by_cases h : ty == .i32 <;> simp [unNwBuilder, h, grows_pure])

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
  let q : AtomWordQuery width :=
    ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
        { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
      mid, u.arg, opRes.1, opRes.2, u.ty, u.inputVal⟩
  obtain ⟨fst₁, wOp⟩ := atomOperand_word_view q ready.before.inv.tick hOpStep.1 ready.argEval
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
      un_nw_opCase (inp := ⟨u, mid, opRes.1, opRes.2, fst₁⟩) ready hIn hOut
        ⟨hOpStep.1, by
          have hw := wOp.word
          dsimp only [q] at hw
          rwa [word_w32_eq] at hw, atomOperand_slots_below (q := q) ready.before.inv.tick hOpStep.1⟩
    rw [lowCode]
    exact
      EvalCommit.Ready.toWide (c :=
        ⟨u.base, .un u.op u.ty u.arg, fst₁, mid, .scalar (unResult u.op u.ty), u.val, c₂,
          .seq opRes.1 c₂⟩)
        (t := ⟨unResult u.op u.ty, n, unNwBuilder u.op u.ty opRes.2⟩)
        ⟨ready.before, ready.chkTy, wOp.fresh, simGrows_atomOperand hOpStep.1,
          grows_toDestWide (.scalar (unResult u.op u.ty)) u.base.low.dest
            (unNwBuilder u.op u.ty opRes.2) (grows_unNwBuilder u.op u.ty opRes.2) _ _ _ h2Ok,
          fun _ r => wOp.reach.seq r⟩
        ⟨rfl, hCase.valEq, hCase.nLt⟩ ⟨hOut, by simpa only [hScopeW] using h2Ok⟩ hCase.makes
  · obtain ⟨c₂, h2Ok, lowCode⟩ :=
      lowerUn_tail_ok (d :=
        toDest width (.scalar (unResult u.op u.ty)) u.base.low.dest
          (unMake width u.op u.ty opRes.2))
        (by
          cases hOp : u.op <;> simp only [hOp, unResult] at hOut rest <;>
            simp only [hOut, ↓reduceIte] at rest <;>
            exact rest)
    obtain ⟨vEq, vLt, makes⟩ :=
      un_reaches (u := ⟨u.base.run.flat, fst₁, opRes.2, u.inputVal, u.val, u.op, u.ty⟩)
        ⟨Nat.le_of_not_lt hIn, Nat.le_of_not_lt hOut, wOp.word, ready.argLt, ready.applied⟩
    dsimp only at vEq vLt makes
    rw [lowCode]
    exact
      EvalCommit.Ready.toNarrow (c :=
        ⟨u.base, .un u.op u.ty u.arg, fst₁, mid, .scalar (unResult u.op u.ty), u.val, c₂,
          .seq opRes.1 c₂⟩)
        (t := ⟨unResult u.op u.ty, _, unMake width u.op u.ty opRes.2⟩)
        ⟨ready.before, ready.chkTy, wOp.fresh, simGrows_atomOperand hOpStep.1,
          grows_toDest width (.scalar (unResult u.op u.ty)) u.base.low.dest
            (unMake width u.op u.ty opRes.2) _ _ _ h2Ok,
          fun _ r => wOp.reach.seq r⟩
        ⟨rfl, vEq, vLt, Nat.le_of_not_lt hOut, by simpa only [hScopeW] using h2Ok, makes⟩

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
      ⟨before, chkTy, vx,
        Inv.atom_lt (c := ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩)
          (q := ⟨arg, ty, x⟩) before.inv.tick vx,
        applied⟩
    by_cases hIn : width.bytes < ty.bytes width
    · obtain ⟨rfl, -⟩ := width_w32_of_wide hIn
      exact un_sim_wide_in _ ready hIn
    · exact un_sim_narrow_in ready hIn

end Millipede.Lower.Sim
