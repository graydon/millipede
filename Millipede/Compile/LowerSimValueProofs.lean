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
  obtain ⟨fst', hOut⟩ :=
    atomWide_word inv (call :=
      ⟨query.atom, query.scalar, query.val, query.code, query.lo, query.hi, query.after⟩)
      ⟨lowered, value, wide⟩
  have hReach :
    Reaches (w := Width.w32.bits) query.invCtx.run.flat query.code query.invCtx.flatState fst' := by
    grind
  have hFresh : OnlyFresh query.invCtx.alloc query.invCtx.flatState fst' := by grind
  have hLo : query.lo.eval fst'.frame = BitVec.ofNat 32 (query.val % 2 ^ 32) := by
    simpa [Width.w32] using
      (show query.lo.eval fst'.frame = BitVec.ofNat Width.w32.bits (query.val % 2 ^ Width.w32.bits)
        by grind)
  have hHi : query.hi.eval fst'.frame = BitVec.ofNat 32 (query.val / 2 ^ 32) := by
    simpa [Width.w32] using
      (show query.hi.eval fst'.frame = BitVec.ofNat Width.w32.bits (query.val / 2 ^ Width.w32.bits)
        by grind)
  exact ⟨fst', hReach, hFresh, hLo, hHi⟩

/-- Named bundle for `toDestWide_stored`'s builder postcondition. This is proof-only evidence. -/
private structure WideOpStep (ctx : Flat.Ctx 32) (a₀ a₁ : Alloc) (code : Flat.Stmt)
    (rlo rhi n : Nat) (fst₁ fst' : Flat.State 32) (charged : Nat) : Prop where
  /-- slot allocation grows monotonically -/
  slotsLe : a₀.nextSlot ≤ a₁.nextSlot
  /-- work budget accounts for the charged work -/
  workLe : a₀.work + charged ≤ a₁.work
  /-- the builder code reaches `fst'` with `charged` extra cost -/
  reach : Reaches ctx code fst₁ { fst' with cost := fst'.cost + charged }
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

/-- Outcome of `toDestWide_stored` bundled by name. This is proof-only evidence. -/
private structure ToDestWideOut (ctx : Flat.Ctx 32) (homeOf : Path → Option PathHome)
    (alloc after : Alloc) (ty : Ty) (val : Val) (dest : Dest) (code : Flat.Stmt)
    (fst fst' : Flat.State 32) (charged : Nat) : Prop where
  /-- work budget accounts for the charged work -/
  workLe : alloc.work + charged ≤ after.work
  /-- the lowered statement reaches `fst'` with `charged` extra cost -/
  reach : Reaches ctx code fst { fst' with cost := fst'.cost + charged }
  /-- the destination holds `val` -/
  stored : Stored (width := .w32) homeOf alloc ty val fst fst' dest

/-- Inputs for `toDestWide_stored_view`. This is data. -/
private structure ToDestWideReq where
  /-- state invariant context before lowering -/
  invCtx : InvStateCtx .w32
  /-- allocator state after `toDestWide` -/
  after : Alloc
  /-- 64-bit scalar type being stored -/
  scalar : Scalar
  /-- numeric value being stored -/
  val : Nat
  /-- destination descriptor -/
  dest : Dest
  /-- lowered statement returned by `toDestWide` -/
  code : Flat.Stmt
  /-- per-slot wide builder passed to `toDestWide` -/
  make : Nat → Nat → M Flat.Stmt

/-- Hypotheses for `toDestWide_stored_view`. This is proof-only evidence. -/
private structure ToDestWideIn (req : ToDestWideReq) : Prop where
  /-- destination is ready to receive the scalar -/
  ready :
    StoreReady req.invCtx.run req.invCtx.scope req.invCtx.alloc req.invCtx.state
      req.invCtx.flatState (.scalar req.scalar) req.dest
  /-- scalar is wider than a 32-bit machine word -/
  wide : Width.w32.bytes < req.scalar.bytes .w32
  /-- scalar value is admitted by its type -/
  admits : Ty.admits .w32 (.scalar req.scalar) (.scalar req.scalar req.val) = true
  /-- builder satisfies `WideOpStep` for fresh result slots -/
  makes :
    ∀ rlo rhi a₀ a₁ mc,
      req.invCtx.alloc.nextSlot ≤ rlo →
        req.invCtx.alloc.nextSlot ≤ rhi →
        rlo < a₀.nextSlot →
        rhi < a₀.nextSlot →
        rlo ≠ rhi →
        req.make rlo rhi a₀ = .ok (mc, a₁) →
        ∃ fst' charged,
          WideOpStep req.invCtx.run.flat a₀ a₁ mc rlo rhi req.val req.invCtx.flatState fst' charged
  /-- `toDestWide` succeeds with `(req.code, req.after)` -/
  lowered :
    toDestWide .w32 (.scalar req.scalar) req.dest req.make req.invCtx.alloc =
      .ok (req.code, req.after)

/-- `toDestWide_stored` produces a named `ToDestWideOut` bundle from a `WideOpStep` builder. -/
private theorem toDestWide_stored_view {req : ToDestWideReq} (inp : ToDestWideIn req) :
    ∃ fst' charged,
      ToDestWideOut req.invCtx.run.flat (homeIn req.invCtx.run req.invCtx.scope) req.invCtx.alloc
        req.after (.scalar req.scalar) (.scalar req.scalar req.val) req.dest req.code
        req.invCtx.flatState fst' charged := by
  obtain ⟨fst', charged, hOut⟩ :=
    toDestWide_stored inp.ready
      ⟨inp.wide, inp.admits, fun rlo rhi a₀ a₁ mc h1 h2 h3 h4 h5 h6 =>
          let ⟨fst₁, ch, step⟩ := inp.makes rlo rhi a₀ a₁ mc h1 h2 h3 h4 h5 h6
          ⟨fst₁, ch, step.slotsLe, step.workLe, step.reach, step.slots, step.dataAddr, step.mem,
          step.world, step.cost, step.lo, step.hi⟩,
        inp.lowered⟩
  obtain ⟨workLe, reach, stored⟩ := hOut
  exact ⟨fst', charged, workLe, reach, stored⟩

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

/-- Context for proving disjointness between an `atomSrc` source and a pair destination. This is
data. -/
private structure AtomSrcCtx (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- the atom being lowered -/
  atom : Atom
  /-- allocator state after `atomSrc` -/
  mid : Alloc
  /-- code returned by `atomSrc` -/
  code : Flat.Stmt
  /-- source descriptor returned by `atomSrc` -/
  src : Src
  /-- type returned by `atomSrc` -/
  ty : Ty

/-- Proof obligations shared by `atomSrc_wide_apart` and `atomSrc_mem_apart`. This is proof-only
evidence. -/
private structure AtomSrcReady {width : Width} (ctx : AtomSrcCtx width) : Prop where
  /-- pre-state invariant for the atom expression -/
  before :
    Before ctx.base.run ctx.base.low ctx.base.chk (.atom ctx.atom) ctx.base.state ctx.base.flatState
  /-- checked expression has a type -/
  chkTy : ∃ t, ctx.base.chk.ty = some t
  /-- `atomSrc` lowers cleanly to `ctx.code`, `ctx.src`, and `ctx.ty` -/
  srcOk :
    atomSrc ctx.base.low.scope ctx.atom ctx.base.low.before =
      .ok ((ctx.code, ctx.src, ctx.ty), ctx.mid)

/-- Wide source halves and pair destination slot for `atomSrc_wide_apart`. This is data. -/
private structure WidePairDest where
  /-- low operand of the wide source -/
  lo : Flat.Operand
  /-- high operand of the wide source -/
  hi : Flat.Operand
  /-- destination slot of the pair -/
  slot : Nat

/-- A wide source produced by `atomSrc` never has its high operand equal to a fresh pair
destination slot. -/
private theorem atomSrc_wide_apart {width : Width} {ctx : AtomSrcCtx width} {dst : WidePairDest}
    (ready : AtomSrcReady ctx) (hSrc : ctx.src = .wide dst.lo dst.hi)
    (hDest : ctx.base.low.dest = .pair dst.slot) : dst.hi ≠ .slot dst.slot := by
  rcases dst with ⟨lo, hi, g⟩
  dsimp only at hSrc hDest ⊢
  obtain ⟨t, hChkTy⟩ := ready.chkTy
  have srcOk := ready.srcOk
  cases hAtom : ctx.atom with
  | unit =>
    rw [hAtom] at srcOk
    obtain ⟨hRes, _⟩ := M.pure_ok.1 (by simpa only [atomSrc] using srcOk)
    simp [hSrc] at hRes
  | lit _ _ =>
    rw [hAtom] at srcOk
    simp only [atomSrc] at srcOk
    split at srcOk
    · obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
      obtain ⟨-, hPair⟩ := Prod.mk.inj hRes
      obtain ⟨hSrcEq, -⟩ := Prod.mk.inj hPair
      rw [← hSrcEq] at hSrc
      cases hSrc
      simp
    · obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
      simp [hSrc] at hRes
  | var idx =>
    rw [hAtom] at srcOk
    simp only [atomSrc, varSrc] at srcOk
    cases hv : ctx.base.low.scope.vars[idx]? with
    | none => simp [hv] at srcOk
    | some var =>
      simp only [hv] at srcOk
      cases home : var.home with
      | none =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        simp [hSrc] at hRes
      | frame _ =>
        simp only [home] at srcOk
        have hPure := simFresh_bind_ok srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 hPure
        simp [hSrc] at hRes
      | slot n =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        obtain ⟨-, hPair⟩ := Prod.mk.inj hRes
        obtain ⟨hSrcEq, -⟩ := Prod.mk.inj hPair
        rw [← hSrcEq] at hSrc
        cases hty : var.ty <;> simp only [hty, Ty.isWide] at hSrc <;> (try cases hSrc)
        split at hSrc
        case isTrue hwide =>
          cases hSrc
          have hwideW : Ty.isWide width var.ty = true := by
            simp only [hty, Ty.isWide, ← ready.before.inv.scopeWidth]
            simpa using hwide
          have hnot :=
            (ready.before.dest t hChkTy).fresh.1 g (by simp [hDest, destSlots]) _
              (List.mem_of_getElem? (cellsOf_var (run := ctx.base.run) hv))
          intro heq
          cases heq
          exact hnot (by simp [varCell, home, hwideW, Cell.slots])
        · cases hSrc

/-- A memory-backed source produced by `atomSrc` uses a fresh address slot distinct from any
pre-existing pair destination slot. -/
private theorem atomSrc_mem_apart {width : Width} {ctx : AtomSrcCtx width}
    (ready : AtomSrcReady ctx) {slot off g : Nat} (hSrc : ctx.src = .mem slot off)
    (hDest : ctx.base.low.dest = .pair g) : slot ≠ g := by
  obtain ⟨t, hChkTy⟩ := ready.chkTy
  have g_lt : g < ctx.base.low.before.nextSlot :=
    ((ready.before.dest t hChkTy).below g (by simp [hDest, destSlots])).1
  have srcOk := ready.srcOk
  cases hAtom : ctx.atom with
  | unit =>
    rw [hAtom] at srcOk
    obtain ⟨hRes, _⟩ := M.pure_ok.1 (by simpa only [atomSrc] using srcOk)
    simp [hSrc] at hRes
  | lit _ _ =>
    rw [hAtom] at srcOk
    simp only [atomSrc] at srcOk
    split at srcOk <;>
      · obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        simp [hSrc] at hRes
  | var idx =>
    rw [hAtom] at srcOk
    simp only [atomSrc, varSrc] at srcOk
    cases hv : ctx.base.low.scope.vars[idx]? with
    | none => simp [hv] at srcOk
    | some var =>
      simp only [hv] at srcOk
      cases home : var.home with
      | none =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        simp [hSrc] at hRes
      | slot _ =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        obtain ⟨-, hPair⟩ := Prod.mk.inj hRes
        obtain ⟨hSrcEq, -⟩ := Prod.mk.inj hPair
        rw [← hSrcEq] at hSrc
        cases hty : var.ty with
        | scalar _ =>
          simp only [hty, Ty.isWide] at hSrc
          split at hSrc <;> cases hSrc
        | _ =>
          simp only [hty, Ty.isWide] at hSrc
          cases hSrc
      | frame _ =>
        simp only [home] at srcOk
        have hPure := simFresh_bind_ok srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 hPure
        obtain ⟨-, hPair⟩ := Prod.mk.inj hRes
        obtain ⟨hSrcEq, -⟩ := Prod.mk.inj hPair
        rw [← hSrcEq] at hSrc
        cases hSrc
        omega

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
  let srcReady : AtomSrcReady ⟨⟨run, low, chk, st, fst⟩, a, mid, srcCode, srcKind, srcTy⟩ :=
    ⟨before, ⟨_, chkTy.symm⟩, hSrc.1⟩
  have pairApart :
    (∀ lo hi g, srcKind = .wide lo hi → low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ slot off g, srcKind = .mem slot off → low.dest = .pair g → slot ≠ g) :=
    ⟨fun lo hi g hs hd => atomSrc_wide_apart (dst := ⟨lo, hi, g⟩) srcReady hs hd, fun _ _ _ hs hd =>
      atomSrc_mem_apart srcReady hs hd⟩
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

/-- Operator, scalar type, operands, and result values for `BinOp.apply_fits`. This is data. -/
private structure BinOpVals where
  /-- the Core binary operator -/
  op : Core.BinOp
  /-- the operand scalar type -/
  ty : Scalar
  /-- left operand value -/
  lhsVal : Nat
  /-- right operand value -/
  rhsVal : Nat
  /-- Core result value -/
  result : Val

/-- A binary operation on numbers of its type gives a scalar of its result type. -/
private theorem BinOp.apply_fits {width : Width} {vals : BinOpVals}
    (h : vals.op.apply width vals.ty vals.lhsVal vals.rhsVal = some vals.result)
    (hx : vals.lhsVal < vals.ty.size width) (hy : vals.rhsVal < vals.ty.size width) :
    vals.result = .scalar (binResult vals.op vals.ty) (valNumber vals.result) ∧
      valNumber vals.result < (binResult vals.op vals.ty).size width := by
  cases vals with
  | mk op ty x y v =>
    dsimp only at h hx hy ⊢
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

/-- Scalar cell query shared by `holds_scalar_lt` and `holds_scalar_ty`. This is data. -/
private structure ScalarCellQuery (width : Width) where
  /-- enclosing path-home map -/
  homeOf : Path → Option PathHome
  /-- Flat state holding the cell -/
  flatState : Flat.State width.bits
  /-- cell being inspected -/
  cell : Cell
  /-- scalar type stored in the cell -/
  scalar : Scalar
  /-- numeric scalar value stored in the cell -/
  val : Nat

/-- A cell that holds a scalar holds a number below its type's size. -/
private theorem holds_scalar_lt {width : Width} {q : ScalarCellQuery width}
    (h : Holds width q.homeOf q.flatState q.cell (.scalar q.scalar q.val)) :
    q.val < q.scalar.size width := by
  rcases hCell : q.cell with ⟨cty, cplace, _⟩
  rw [hCell] at h
  cases cplace with
  | none => simp [Holds] at h
  | pair
    _ =>
    cases cty <;> simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    grind
  | slot
    _ =>
    cases cty <;>
      simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, reduceCtorEq,
        false_and] at h
    obtain ⟨⟨hEq, hLt⟩, -⟩ := h
    rw [← hEq]
    exact hLt
  | mem _ =>
    obtain ⟨_, enc, -⟩ := h
    cases cty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at enc
    split at enc <;> cases enc
    next hMatch =>
      rw [← hMatch.1]
      exact hMatch.2

/-- A cell of a scalar type that holds a scalar holds one of its type. -/
private theorem holds_scalar_ty {width : Width} {q : ScalarCellQuery width} {s : Scalar}
    (h : Holds width q.homeOf q.flatState q.cell (.scalar q.scalar q.val))
    (ty : q.cell.ty = .scalar s) : q.scalar = s := by
  rcases hCell : q.cell with ⟨cty, cp, _⟩
  rw [hCell] at h ty
  dsimp only at ty
  subst ty
  cases cp with
  | none => cases h.1
  | pair _ =>
    simp only [Holds] at h
    exact h.1.symm
  | slot _ =>
    simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hEq, -⟩, -⟩ := h
    first
    | exact hEq
    | exact hEq.symm
  | mem _ =>
    obtain ⟨_, enc, -⟩ := h
    simp only [Ty.encodeIn, Ty.encode] at enc
    split at enc <;> cases enc
    first
    | exact ‹q.scalar = s ∧ _›.1
    | exact ‹s = q.scalar ∧ _›.1.symm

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
    refine
      holds_scalar_ty (q := ⟨homeIn run scope, fst, _, s', n⟩)
        (inv.cells.2 idx _ _ (cellsOf_var hv) value) ?_
    dsimp only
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
    exact
      holds_scalar_lt (q := ⟨homeIn run scope, fst, _, s, n⟩)
        (inv.cells.2 idx _ _ (List.getElem?_eq_getElem lt) value)

/-- A word-slot source produced by `atomSrc` lies below the allocator's `nextSlot`. -/
private theorem atomSrc_word_slot_below {width : Width} {q : AtomWordQuery width} {ty : Ty}
    {k : Nat}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (srcOk :
      atomSrc q.invCtx.scope q.atom q.invCtx.alloc = .ok ((q.code, .word (.slot k), ty), q.after)) :
    k < q.after.nextSlot := by
  cases hAtom : q.atom with
  | unit =>
    rw [hAtom] at srcOk
    obtain ⟨hRes, _⟩ := M.pure_ok.1 (by simpa only [atomSrc] using srcOk)
    simp at hRes
  | lit =>
    rw [hAtom] at srcOk
    simp only [atomSrc] at srcOk
    split at srcOk <;>
      · obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        simp at hRes
  | var idx =>
    rw [hAtom] at srcOk
    cases hv : q.invCtx.scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at srcOk
    | some var =>
      have cell := List.mem_of_getElem? (cellsOf_var (run := q.invCtx.run) hv)
      simp only [atomSrc, varSrc, hv] at srcOk
      cases home : var.home with
      | none =>
        simp only [home] at srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 srcOk
        simp at hRes
      | frame _ =>
        simp only [home] at srcOk
        have hPure := simFresh_bind_ok srcOk
        obtain ⟨hRes, _⟩ := M.pure_ok.1 hPure
        simp at hRes
      | slot m =>
        simp only [home] at srcOk
        obtain ⟨hRes, hMid⟩ := M.pure_ok.1 srcOk
        rw [← hMid]
        obtain ⟨-, hPair⟩ := Prod.mk.inj hRes
        obtain ⟨hSrc, -⟩ := Prod.mk.inj hPair
        have hnotWide : ¬Ty.isWide q.invCtx.scope.width var.ty = true := by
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
        have hMem : k ∈ (cellsOf q.invCtx.run q.invCtx.scope).flatMap Cell.slots := by
          refine List.mem_flatMap.2 ⟨varCell width q.invCtx.run.dataAddr var, cell, ?_⟩
          rw [hk]
          cases hty : var.ty <;> (try rw [hty] at hnw') <;>
            simp [varCell, home, hty, hnw', Cell.slots]
        exact (inv.allocated.slots k hMem).1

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

/-- Inputs for executing `binCode` on two already-evaluated operands. This is data. -/
private structure BinCodeInput (width : Width) where
  /-- the Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- the starting Flat state -/
  flatState : Flat.State width.bits
  /-- the Core binary operator -/
  op : Core.BinOp
  /-- the operand scalar type -/
  ty : Scalar
  /-- the left operand's natural value -/
  lhsVal : Nat
  /-- the right operand's natural value -/
  rhsVal : Nat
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
  /-- the left operand holds `inp.lhsVal`'s word -/
  lhsWord :
    inp.lhs.eval inp.flatState.frame = BitVec.ofNat width.bits (inp.ty.word width inp.lhsVal)
  /-- the right operand holds `inp.rhsVal`'s word -/
  rhsWord :
    inp.rhs.eval inp.flatState.frame = BitVec.ofNat width.bits (inp.ty.word width inp.rhsVal)
  /-- `inp.lhsVal` fits in `inp.ty` -/
  lhsLt : inp.lhsVal < inp.ty.size width
  /-- `inp.rhsVal` fits in `inp.ty` -/
  rhsLt : inp.rhsVal < inp.ty.size width
  /-- Core's binary operator yields `inp.res` -/
  applied : inp.op.apply width inp.ty inp.lhsVal inp.rhsVal = some inp.res

/-- The code of a binary operation on the operands' words puts the Core result's word in its
slot. -/
private theorem binCode_reaches {width : Width} (inp : BinCodeInput width)
    (ready : BinCodeReady inp) :
    Reaches inp.ctx (binCode width inp.op inp.ty inp.slot inp.lhs inp.rhs) inp.flatState
      { inp.flatState with
        frame :=
          inp.flatState.frame.set inp.slot
            (BitVec.ofNat width.bits
              ((binResult inp.op inp.ty).word width (valNumber inp.res))) } := by
  have hExec :=
    exec_binCode ⟨inp.ctx, 0, inp.flatState⟩ ⟨inp.op, inp.ty, inp.slot, inp.lhs, inp.rhs⟩
  rw [ready.lhsWord, ready.rhsWord,
    binWord_correct ⟨inp.op, inp.ty, inp.lhsVal, inp.rhsVal, inp.res⟩ ready.small
      ⟨ready.lhsLt, ready.rhsLt⟩ ready.applied] at hExec
  exact ⟨3, hExec⟩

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

/-- Two already-evaluated 64-bit operands on a 32-bit target. This is data. -/
private structure WideBinOps where
  /-- code for the left wide operand -/
  lhsCode : Flat.Stmt
  /-- low 32-bit operand of the left value -/
  alo : Flat.Operand
  /-- high 32-bit operand of the left value -/
  ahi : Flat.Operand
  /-- allocator state after lowering the left operand -/
  afterLhs : Alloc
  /-- code for the right wide operand -/
  rhsCode : Flat.Stmt
  /-- low 32-bit operand of the right value -/
  blo : Flat.Operand
  /-- high 32-bit operand of the right value -/
  bhi : Flat.Operand
  /-- allocator state after lowering both operands -/
  afterRhs : Alloc
  /-- Flat state after evaluating both operands -/
  fst₂ : Flat.State 32

/-- Slot bounds for two evaluated 64-bit operands on a 32-bit target. This is proof-only
evidence. -/
private structure WideBinBounds (b : BinStart .w32) (ops : WideBinOps) : Prop where
  /-- left low operand slots lie below `ops.afterRhs.nextSlot` -/
  aloBelow : ∀ m ∈ operandSlots ops.alo, m < ops.afterRhs.nextSlot
  /-- left high operand slots lie below `ops.afterRhs.nextSlot` -/
  ahiBelow : ∀ m ∈ operandSlots ops.ahi, m < ops.afterRhs.nextSlot
  /-- right low operand slots lie below `ops.afterRhs.nextSlot` -/
  bloBelow : ∀ m ∈ operandSlots ops.blo, m < ops.afterRhs.nextSlot
  /-- right high operand slots lie below `ops.afterRhs.nextSlot` -/
  bhiBelow : ∀ m ∈ operandSlots ops.bhi, m < ops.afterRhs.nextSlot
  /-- `b.lhsVal < 2 ^ 64` -/
  lhsLt64 : b.lhsVal < 2 ^ 64
  /-- `b.rhsVal < 2 ^ 64` -/
  rhsLt64 : b.rhsVal < 2 ^ 64

/-- Evaluated word equalities for two 64-bit operands on a 32-bit target. This is proof-only
evidence. -/
private structure WideBinWords (b : BinStart .w32) (ops : WideBinOps) : Prop where
  /-- left low operand holds `b.lhsVal % 2 ^ 32` -/
  lhsLo : ops.alo.eval ops.fst₂.frame = BitVec.ofNat 32 (b.lhsVal % 2 ^ 32)
  /-- left high operand holds `b.lhsVal / 2 ^ 32` -/
  lhsHi : ops.ahi.eval ops.fst₂.frame = BitVec.ofNat 32 (b.lhsVal / 2 ^ 32)
  /-- right low operand holds `b.rhsVal % 2 ^ 32` -/
  rhsLo : ops.blo.eval ops.fst₂.frame = BitVec.ofNat 32 (b.rhsVal % 2 ^ 32)
  /-- right high operand holds `b.rhsVal / 2 ^ 32` -/
  rhsHi : ops.bhi.eval ops.fst₂.frame = BitVec.ofNat 32 (b.rhsVal / 2 ^ 32)
  /-- operand scalar type is 64-bit -/
  ty64 : b.ty = .u64 ∨ b.ty = .i64

/-- Proof obligations for two evaluated 64-bit operands on a 32-bit target. This is proof-only
evidence. -/
private structure WideBinOpsOk (b : BinStart .w32) (ops : WideBinOps) : Prop where
  /-- allocator grows across the first operand -/
  growsLhs : Alloc.Grows b.base.low.before ops.afterLhs
  /-- allocator grows across the second operand -/
  growsRhs : Alloc.Grows ops.afterLhs ops.afterRhs
  /-- both operand statements reach `ops.fst₂` -/
  reach :
    ∀ rest fst',
      Reaches b.base.run.flat rest ops.fst₂ fst' →
        Reaches b.base.run.flat (.seq ops.lhsCode (.seq ops.rhsCode rest))
          { b.base.flatState with cost := b.base.flatState.cost + 1 } fst'
  /-- the two operand statements alone reach `ops.fst₂` -/
  reachPair :
    Reaches b.base.run.flat (.seq ops.lhsCode ops.rhsCode)
      { b.base.flatState with cost := b.base.flatState.cost + 1 } ops.fst₂
  /-- only temporaries above `b.base.low.before` changed -/
  fresh :
    OnlyFresh b.base.low.before { b.base.flatState with cost := b.base.flatState.cost + 1 } ops.fst₂
  /-- operand slot and 64-bit range bounds -/
  bounds : WideBinBounds b ops
  /-- evaluated 32-bit halves and 64-bit scalar tag -/
  words : WideBinWords b ops

/-- Raw lowering results of the two 64-bit operands before execution. This is data. -/
private structure WideBinRaw where
  /-- lowered left operand statement -/
  lhsCode : Flat.Stmt
  /-- low operand of the left value -/
  alo : Flat.Operand
  /-- high operand of the left value -/
  ahi : Flat.Operand
  /-- allocator state after lowering the left operand -/
  afterLhs : Alloc
  /-- lowered right operand statement -/
  rhsCode : Flat.Stmt
  /-- low operand of the right value -/
  blo : Flat.Operand
  /-- high operand of the right value -/
  bhi : Flat.Operand
  /-- allocator state after lowering the right operand -/
  afterRhs : Alloc

/-- Evaluating two 64-bit operands sequentially produces a `WideBinOpsOk` bundle. -/
private theorem eval_wide_bin_ops {b : BinStart .w32} {raw : WideBinRaw} (ok : BinStartOk b)
    (hty64 : b.ty = .u64 ∨ b.ty = .i64)
    (h1 :
      atomWide b.base.low.scope b.lhs b.base.low.before =
        .ok ((raw.lhsCode, raw.alo, raw.ahi), raw.afterLhs))
    (h2 :
      atomWide b.base.low.scope b.rhs raw.afterLhs =
        .ok ((raw.rhsCode, raw.blo, raw.bhi), raw.afterRhs)) :
    ∃ fst₂,
      WideBinOpsOk b
        ⟨raw.lhsCode, raw.alo, raw.ahi, raw.afterLhs, raw.rhsCode, raw.blo, raw.bhi, raw.afterRhs,
          fst₂⟩ := by
  have hwide : Width.w32.bytes < b.ty.bytes .w32 := by
    rcases hty64 with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have inv := ok.before.inv.tick
  have g1 := simGrows_atomWide h1
  have g2 := simGrows_atomWide h2
  obtain ⟨fst₁, w₁⟩ :=
    atomWide_word_out (query :=
      ⟨⟨b.base.run, b.base.low.scope, b.base.low.before, b.base.state.tick,
          { b.base.flatState with cost := b.base.flatState.cost + 1 }⟩,
        raw.afterLhs, b.lhs, raw.lhsCode, raw.alo, raw.ahi, b.ty, b.lhsVal⟩)
      inv h1 (Atom.evalScalar_eval ok.lhsEval) hwide
  have inv₁ := (w₁.fresh.inv inv).realloc (inv.allocated.grow g1)
  obtain ⟨fst₂, w₂⟩ :=
    atomWide_word_out (query :=
      ⟨⟨b.base.run, b.base.low.scope, raw.afterLhs, b.base.state.tick, fst₁⟩, raw.afterRhs, b.rhs,
        raw.rhsCode, raw.blo, raw.bhi, b.ty, b.rhsVal⟩)
      inv₁ h2 (Atom.evalScalar_eval ok.rhsEval) hwide
  have aloB₁ := atomWide_below inv (Atom.evalScalar_eval ok.lhsEval) h1
  have halo₂ : raw.alo.eval fst₂.frame = BitVec.ofNat 32 (b.lhsVal % 2 ^ 32) := by
    cases hAlo : raw.alo with
    | imm _ => simpa [hAlo, Width.w32] using w₁.lo
    | slot k =>
      have hLo := w₁.lo
      simp only [hAlo, Flat.Operand.eval] at hLo ⊢
      rw [w₂.fresh.slots k (aloB₁ k (by simp [hAlo, operandSlots]))]
      simpa [Width.w32] using hLo
  have hahi₂ : raw.ahi.eval fst₂.frame = BitVec.ofNat 32 (b.lhsVal / 2 ^ 32) := by
    cases hAhi : raw.ahi with
    | imm _ => simpa [hAhi, Width.w32] using w₁.hi
    | slot k =>
      have hHi := w₁.hi
      simp only [hAhi, Flat.Operand.eval] at hHi ⊢
      rw [w₂.fresh.slots k (aloB₁ k (by simp [hAhi, operandSlots]))]
      simpa [Width.w32] using hHi
  exact
    ⟨fst₂,
      { growsLhs := g1, growsRhs := g2
        reach := fun _ _ r => w₁.reach.seq (w₂.reach.seq r)
        reachPair := w₁.reach.seq w₂.reach
        fresh := w₁.fresh.trans (w₂.fresh.mono g1.slots)
        bounds :=
          ⟨fun m hm => Nat.lt_of_lt_of_le (aloB₁ m (by simp [hm])) g2.slots, fun m hm =>
            Nat.lt_of_lt_of_le (aloB₁ m (by simp [hm])) g2.slots, fun m hm =>
            atomWide_below inv₁ (Atom.evalScalar_eval ok.rhsEval) h2 m (by simp [hm]), fun m hm =>
            atomWide_below inv₁ (Atom.evalScalar_eval ok.rhsEval) h2 m (by simp [hm]), by
            have ltx := ok.lhsLt
            rcases hty64 with h | h <;> simpa [h, Scalar.size] using ltx, by
            have lty := ok.rhsLt
            rcases hty64 with h | h <;> simpa [h, Scalar.size] using lty⟩
        words :=
          ⟨halo₂, hahi₂, by simpa [Width.w32] using w₂.lo, by simpa [Width.w32] using w₂.hi,
            hty64⟩ }⟩

/-- Named bundle for `binWideCmpCode_reaches`. This is proof-only evidence. -/
private structure WideCmpOut (ctx : Flat.Ctx 32) (allocBefore allocAfter : Alloc) (t : Nat)
    (cmp : Flat.Stmt) (fst₂ st' : Flat.State 32) (v : Val) : Prop where
  /-- slot allocation grows monotonically -/
  slotsLe : allocBefore.nextSlot ≤ allocAfter.nextSlot
  /-- work budget is unchanged -/
  workEq : allocAfter.work = allocBefore.work
  /-- the comparison code reaches `st'` -/
  reach : Reaches ctx cmp fst₂ st'
  /-- slots below `allocBefore.nextSlot` other than `t` are unchanged -/
  slots : ∀ k < allocBefore.nextSlot, k ≠ t → st'.frame.slots k = fst₂.frame.slots k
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
  allocBefore : Alloc
  /-- allocator state after `binWideCmpCode` -/
  allocAfter : Alloc
  /-- destination slot for the boolean result -/
  slot : Nat
  /-- lowered comparison statement -/
  cmp : Flat.Stmt

/-- Proof obligations for `wideCmp_out`. This is proof-only evidence. -/
private structure WideCmpReqOk (b : BinStart .w32) (ops : WideBinOps) (req : WideCmpReq) :
    Prop where
  /-- starting allocator is at or above `ops.afterRhs` -/
  ext : ops.afterRhs.nextSlot ≤ req.allocBefore.nextSlot
  /-- `binWideCmpCode` succeeds into `req.slot` -/
  cmpOk :
    binWideCmpCode b.op b.ty req.slot ops.alo ops.ahi ops.blo ops.bhi req.allocBefore =
      .ok (req.cmp, req.allocAfter)

/-- `binWideCmpCode_reaches` produces a named `WideCmpOut` bundle. -/
private theorem wideCmp_out {b : BinStart .w32} {ops : WideBinOps} {req : WideCmpReq}
    (ok : BinStartOk b) (opsOk : WideBinOpsOk b ops) (reqOk : WideCmpReqOk b ops req) :
    ∃ st',
      WideCmpOut b.base.run.flat req.allocBefore req.allocAfter req.slot req.cmp ops.fst₂ st'
        b.val := by
  obtain ⟨st', hCmp⟩ :=
    binWideCmpCode_reaches
      ⟨b.base.run.flat, req.allocBefore, req.allocAfter, req.cmp, b.op, b.ty, req.slot, ops.alo,
        ops.ahi, ops.blo, ops.bhi, ops.fst₂, b.lhsVal, b.rhsVal, b.val⟩
      ⟨reqOk.cmpOk, fun m hm => Nat.lt_of_lt_of_le (opsOk.bounds.aloBelow m hm) reqOk.ext,
        fun m hm => Nat.lt_of_lt_of_le (opsOk.bounds.ahiBelow m hm) reqOk.ext, fun m hm =>
        Nat.lt_of_lt_of_le (opsOk.bounds.bloBelow m hm) reqOk.ext, fun m hm =>
        Nat.lt_of_lt_of_le (opsOk.bounds.bhiBelow m hm) reqOk.ext, opsOk.words.lhsLo,
        opsOk.words.lhsHi, opsOk.words.rhsLo, opsOk.words.rhsHi, opsOk.bounds.lhsLt64,
        opsOk.bounds.rhsLt64, ok.applied, opsOk.words.ty64⟩
  simp only [BinWideCmpPost] at hCmp
  exact ⟨st', by constructor <;> grind⟩

/-- Proof obligations for a wide comparison targeting `.slot t`. This is proof-only evidence. -/
private structure WideCmpSlotReq (b : BinStart .w32) (ops : WideBinOps) (t : Nat) : Prop where
  /-- the result type is boolean -/
  resBool : binResult b.op b.ty = .bool
  /-- the destination is `.slot t` -/
  destSlot : b.base.low.dest = .slot t
  /-- the lowered continuation emits `binWideCmpCode` into `t` -/
  rest :
    (do
          let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
          pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode, cmp]))
        ops.afterRhs =
      .ok (b.base.low.code, b.base.low.after)

/-- Wide comparison targeting `.slot t` directly computes the boolean result into `t`. -/
private theorem bin_wide_cmp_slot {b : BinStart .w32} {ops : WideBinOps} {t : Nat}
    (ok : BinStartOk b) (opsOk : WideBinOpsOk b ops) (req : WideCmpSlotReq b ops t) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  obtain ⟨cmp, a', hCmpStep⟩ := simBind_ok req.rest
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 hCmpStep.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨st', cOut⟩ :=
    wideCmp_out (req := ⟨ops.afterRhs, b.base.low.after, t, cmp⟩) ok opsOk
      ⟨Nat.le_refl _, hCmpStep.1⟩
  have chkTy : b.base.chk.ty = some (.scalar .bool) := by
    rw [← req.resBool]
    exact ok.chkTy
  rw [← lowCode]
  refine
    ok.before.stores chkTy opsOk.fresh
      ⟨opsOk.growsLhs.trans opsOk.growsRhs,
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
    (∃ lo hi, b.base.low.dest = .wide lo hi) ∨
      (∃ g, b.base.low.dest = .pair g) ∨ (∃ a o, b.base.low.dest = .mem a o)
  /-- the lowered continuation allocates a fresh slot, runs `binWideCmpCode`, and copies it -/
  rest :
    (do
          let t ← freshSlot
          let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
          let cp ← copy b.base.low.scope.width (.scalar .bool) (.word (.slot t)) b.base.low.dest
          pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode, cmp, cp]))
        ops.afterRhs =
      .ok (b.base.low.code, b.base.low.after)

/-- A non-slot destination's read slots all lie below `ops.afterRhs.nextSlot`. -/
private theorem wide_cmp_destReads_below {b : BinStart .w32} {ops : WideBinOps}
    (ready :
      StoreReady b.base.run b.base.low.scope ops.afterRhs b.base.state.tick ops.fst₂ (.scalar .bool)
        b.base.low.dest)
    (hDestKind :
      (∃ lo hi, b.base.low.dest = .wide lo hi) ∨
        (∃ g, b.base.low.dest = .pair g) ∨ (∃ a o, b.base.low.dest = .mem a o)) :
    ∀ k ∈ destReads b.base.low.dest, k < ops.afterRhs.nextSlot := by
  intro k hk
  rcases hDestKind with ⟨lo, hi, hd⟩ | ⟨g, hd⟩ | ⟨a, o, hd⟩
  · rw [hd] at hk
    simp only [destReads] at hk
    exact absurd hk List.not_mem_nil
  · rw [hd] at hk
    simp only [destReads] at hk
    exact absurd hk List.not_mem_nil
  · have hSlot : k ∈ destSlots b.base.low.dest := by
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

/-- The fresh boolean slot produced by `binWideCmpCode` satisfies `CopyReady` for a non-slot
destination. -/
private theorem wide_cmp_copyReady {s : WideCmpCopyState}
    (ready :
      StoreReady s.start.base.run s.start.base.low.scope s.ops.afterRhs s.start.base.state.tick
        s.ops.fst₂ (.scalar .bool) s.start.base.low.dest)
    (cOut :
      WideCmpOut s.start.base.run.flat
        { s.ops.afterRhs with nextSlot := s.ops.afterRhs.nextSlot + 1 } s.afterCmp
        s.ops.afterRhs.nextSlot s.cmp s.ops.fst₂ s.afterState s.start.val)
    (destReads_below : ∀ k ∈ destReads s.start.base.low.dest, k < s.ops.afterRhs.nextSlot) :
    OnlyFresh s.ops.afterRhs s.ops.fst₂ s.afterState ∧
      CopyReady (width := .w32) (homeIn s.start.base.run s.start.base.low.scope) s.ops.afterRhs
        s.afterCmp s.afterState (.scalar .bool) (.scalar .bool (valNumber s.start.val))
        (.word (.slot s.ops.afterRhs.nextSlot)) s.start.base.low.dest := by
  have fcmp : OnlyFresh s.ops.afterRhs s.ops.fst₂ s.afterState :=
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
        have aBelow : a < s.ops.afterRhs.nextSlot :=
          destReads_below a
            (by
              rw [hd]
              simp [destReads])
        rw [fcmp.slots a aBelow, fcmp.mem]
        have readyMem :
          StoreReady s.start.base.run s.start.base.low.scope s.ops.afterRhs s.start.base.state.tick
            s.ops.fst₂ (.scalar .bool) (.mem a o) := by
          rw [← hd]
          exact ready
        exact DestOk.room readyMem pos
      pairApart := ⟨nofun, nofun, nofun⟩
      memApart := nofun }

/-- Wide comparison targeting a non-slot destination writes into a fresh slot and copies it. -/
private theorem bin_wide_cmp_copy {b : BinStart .w32} {ops : WideBinOps} (ok : BinStartOk b)
    (opsOk : WideBinOpsOk b ops) (req : WideCmpCopyReq b ops) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  have hAfterFresh := simFresh_bind_ok req.rest
  obtain ⟨cmp, a₁, hCmpStep⟩ := simBind_ok hAfterFresh
  obtain ⟨cp, a₂, hCpStep⟩ := simBind_ok hCmpStep.2
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 hCpStep.2
  subst hAfter
  simp only [seqs] at lowCode
  let m2' : Alloc := { ops.afterRhs with nextSlot := ops.afterRhs.nextSlot + 1 }
  obtain ⟨st', cOut⟩ :=
    wideCmp_out (req := ⟨m2', a₁, ops.afterRhs.nextSlot, cmp⟩) ok opsOk ⟨Nat.le_succ _, hCmpStep.1⟩
  have chkTy : b.base.chk.ty = some (.scalar .bool) := by
    rw [← req.resBool]
    exact ok.chkTy
  have gCmp :=
    grows_binWideCmpCode b.op b.ty ops.afterRhs.nextSlot ops.alo ops.ahi ops.blo ops.bhi _ _ _
      hCmpStep.1
  have gCp :=
    grows_copy b.base.low.scope.width (.scalar .bool) (.word (.slot ops.afterRhs.nextSlot))
      b.base.low.dest _ _ _ hCpStep.1
  rw [← lowCode]
  refine
    ok.before.storesCharged chkTy opsOk.fresh
      ⟨opsOk.growsLhs.trans opsOk.growsRhs,
        (Alloc.Grows.bump ops.afterRhs 1).trans (gCmp.trans gCp)⟩
      (by simp) fun ready => ?_
  have hCpW :
    copy .w32 (.scalar .bool) (.word (.slot ops.afterRhs.nextSlot)) b.base.low.dest a₁ =
      .ok (cp, b.base.low.after) := by
    have hScopeW := ok.before.inv.scopeWidth
    rw [hScopeW] at hCpStep
    exact hCpStep.1
  have destReads_below := wide_cmp_destReads_below ready req.destKind
  obtain ⟨fcmp, copyReady⟩ :=
    wide_cmp_copyReady (s := ⟨b, ops, a₁, cmp, st'⟩) ready cOut destReads_below
  obtain ⟨fst₃, charged, cCopy⟩ :=
    copy_stored_view
      ⟨b.base.run.flat, homeIn b.base.run b.base.low.scope, a₁, b.base.low.after, .scalar .bool,
        .scalar .bool (valNumber b.val), .word (.slot ops.afterRhs.nextSlot), b.base.low.dest, cp,
        st'⟩
      copyReady hCpW
  have wle : a₁.work + charged ≤ b.base.low.after.work := cCopy.workLe
  have gwCmp := gCmp.work
  have gw1 := opsOk.growsLhs.work
  have gw2 := opsOk.growsRhs.work
  rw [cOut.valEq]
  exact
    ⟨fst₃, charged, by omega, opsOk.reach (cmp.seq cp) _ (cOut.reach.seq cCopy.reach),
      Stored.prefix fcmp destReads_below cCopy.stored⟩

/-- A wide comparison on a 32-bit target simulates across all destination kinds. -/
private theorem bin_sim_wide_cmp {b : BinStart .w32} {ops : WideBinOps} (ok : BinStartOk b)
    (opsOk : WideBinOpsOk b ops) (hCmp : b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le)
    (rest :
      (match b.op with
          | .eq | .ne | .lt | .le =>
            match b.base.low.dest with
            | .none => pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode])
            | .slot t => do
              let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
              pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode, cmp])
            | _ => do
              let t ← freshSlot
              let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
              let cp ← copy b.base.low.scope.width (.scalar .bool) (.word (.slot t)) b.base.low.dest
              pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode, cmp, cp])
          | _ => do
            let code ←
              toDestWide b.base.low.scope.width (.scalar b.ty) b.base.low.dest fun rlo rhi =>
                  binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi
            pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode, code]))
          ops.afterRhs =
        .ok (b.base.low.code, b.base.low.after)) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  have hRes : binResult b.op b.ty = .bool := by rcases hCmp with h | h | h | h <;> rw [h] <;> rfl
  have restCmp :
    (match b.base.low.dest with
        | .none => pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode])
        | .slot t => do
          let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
          pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode, cmp])
        | _ => do
          let t ← freshSlot
          let cmp ← binWideCmpCode b.op b.ty t ops.alo ops.ahi ops.blo ops.bhi
          let cp ← copy b.base.low.scope.width (.scalar .bool) (.word (.slot t)) b.base.low.dest
          pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode, cmp, cp]))
        ops.afterRhs =
      .ok (b.base.low.code, b.base.low.after) := by
    rcases hCmp with h | h | h | h <;> simp only [h] at rest ⊢ <;> exact rest
  cases hdest : b.base.low.dest with
  | none =>
    rw [hdest] at restCmp
    dsimp only at restCmp
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 restCmp
    simp only [seqs] at lowCode
    have chkTy : b.base.chk.ty = some (.scalar .bool) := by
      rw [← hRes]
      exact ok.chkTy
    rw [← hdest, ← lowCode]
    refine
      ok.before.stores chkTy opsOk.fresh
        ⟨opsOk.growsLhs.trans opsOk.growsRhs, by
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

/-- Non-comparison 64-bit binary operations on 32-bit targets satisfy the `WideOpStep` builder
obligation. -/
private theorem bin_wide_makes {b : BinStart .w32} {ops : WideBinOps} (ok : BinStartOk b)
    (opsOk : WideBinOpsOk b ops) (notCmp : ¬(b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le)) :
    ∀ rlo rhi a₀ a₁ mc,
      ops.afterRhs.nextSlot ≤ rlo →
        ops.afterRhs.nextSlot ≤ rhi →
        rlo < a₀.nextSlot →
        rhi < a₀.nextSlot →
        rlo ≠ rhi →
        binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi a₀ = .ok (mc, a₁) →
        ∃ (fst' : Flat.State 32) (charged : Nat),
          WideOpStep b.base.run.flat a₀ a₁ mc rlo rhi (valNumber b.val) ops.fst₂ fst' charged := by
  intro rlo rhi a₀ a₁ mc hrlo_ge hrhi_ge hrlo_lt hrhi_lt hrNe hmc
  have aloB₀ : ∀ m ∈ operandSlots ops.alo, m < a₀.nextSlot := fun m hm =>
    Nat.lt_of_lt_of_le (opsOk.bounds.aloBelow m hm) (by omega)
  have ahiB₀ : ∀ m ∈ operandSlots ops.ahi, m < a₀.nextSlot := fun m hm =>
    Nat.lt_of_lt_of_le (opsOk.bounds.ahiBelow m hm) (by omega)
  have bloB₀ : ∀ m ∈ operandSlots ops.blo, m < a₀.nextSlot := fun m hm =>
    Nat.lt_of_lt_of_le (opsOk.bounds.bloBelow m hm) (by omega)
  have bhiB₀ : ∀ m ∈ operandSlots ops.bhi, m < a₀.nextSlot := fun m hm =>
    Nat.lt_of_lt_of_le (opsOk.bounds.bhiBelow m hm) (by omega)
  have rloNot :
    rlo ∉ operandSlots ops.alo ∧
      rlo ∉ operandSlots ops.ahi ∧ rlo ∉ operandSlots ops.blo ∧ rlo ∉ operandSlots ops.bhi :=
    ⟨fun h => by
      have := opsOk.bounds.aloBelow rlo h
      omega, fun h => by
      have := opsOk.bounds.ahiBelow rlo h
      omega, fun h => by
      have := opsOk.bounds.bloBelow rlo h
      omega, fun h => by
      have := opsOk.bounds.bhiBelow rlo h
      omega⟩
  have rhiNot :
    rhi ∉ operandSlots ops.alo ∧
      rhi ∉ operandSlots ops.ahi ∧ rhi ∉ operandSlots ops.blo ∧ rhi ∉ operandSlots ops.bhi :=
    ⟨fun h => by
      have := opsOk.bounds.aloBelow rhi h
      omega, fun h => by
      have := opsOk.bounds.ahiBelow rhi h
      omega, fun h => by
      have := opsOk.bounds.bloBelow rhi h
      omega, fun h => by
      have := opsOk.bounds.bhiBelow rhi h
      omega⟩
  obtain ⟨st', hOp⟩ :=
    binWideCode_reaches (c :=
      ⟨b.base.run.flat, a₀, a₁, mc, b.op, b.ty, rlo, rhi, ops.alo, ops.ahi, ops.blo, ops.bhi,
        ops.fst₂, b.lhsVal, b.rhsVal, b.val⟩)
      ⟨opsOk.words.ty64, hmc,
        ⟨hrlo_lt, hrhi_lt, hrNe, aloB₀, ahiB₀, bloB₀, bhiB₀,
          ⟨rloNot.1, rloNot.2.1, rloNot.2.2.1, rloNot.2.2.2⟩,
          ⟨rhiNot.1, rhiNot.2.1, rhiNot.2.2.1, rhiNot.2.2.2⟩, opsOk.bounds.lhsLt64,
          opsOk.bounds.rhsLt64, opsOk.words.lhsLo, opsOk.words.lhsHi, opsOk.words.rhsLo,
          opsOk.words.rhsHi⟩,
        ok.applied⟩
      ⟨fun h => notCmp (.inl h), fun h => notCmp (.inr (.inl h)), fun h =>
        notCmp (.inr (.inr (.inl h))), fun h => notCmp (.inr (.inr (.inr h)))⟩
  have hReach : Reaches (w := 32) b.base.run.flat mc ops.fst₂ st' := by grind
  have hCost : st'.cost = ops.fst₂.cost + (a₁.work - a₀.work) := by grind
  have hWorkLe : a₀.work ≤ a₁.work := by grind
  exact
    ⟨{ st' with cost := ops.fst₂.cost }, a₁.work - a₀.work, by grind, by omega, by
      cases st'
      dsimp only at hCost ⊢
      subst hCost
      exact hReach, by grind, by grind, by grind, by grind, rfl, by grind, by grind⟩

/-- A non-comparison 64-bit binary operation on a 32-bit target simulates via `toDestWide_stored`. -/
private theorem bin_sim_wide_arith {b : BinStart .w32} {ops : WideBinOps} (ok : BinStartOk b)
    (opsOk : WideBinOpsOk b ops) (notCmp : ¬(b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le))
    (rest :
      (do
            let code ←
              toDestWide b.base.low.scope.width (.scalar b.ty) b.base.low.dest fun rlo rhi =>
                  binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi
            pure (seqs [.tick 1, ops.lhsCode, ops.rhsCode, code]))
          ops.afterRhs =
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
  have g3 :=
    grows_toDestWide (.scalar b.ty) b.base.low.dest
      (fun rlo rhi => binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi)
      (fun rlo rhi => grows_binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi) _ _ _
      h3Step.1
  rw [← lowCode]
  refine
    ok.before.storesCharged chkTy opsOk.fresh ⟨opsOk.growsLhs.trans opsOk.growsRhs, g3⟩ (by simp)
      fun ready => ?_
  have h3W :
    toDestWide .w32 (.scalar b.ty) b.base.low.dest
        (fun rlo rhi => binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi)
        ops.afterRhs =
      .ok (c3, b.base.low.after) := by
    have hScopeW := ok.before.inv.scopeWidth
    rw [hScopeW] at h3Step
    exact h3Step.1
  have hwide : Width.w32.bytes < b.ty.bytes .w32 := by
    rcases opsOk.words.ty64 with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have hadmits : Ty.admits .w32 (.scalar b.ty) (.scalar b.ty (valNumber b.val)) = true := by
    simp [Ty.admits, vLt]
  obtain ⟨fst₃, charged, tdOut⟩ :=
    toDestWide_stored_view (req :=
      ⟨⟨b.base.run, b.base.low.scope, ops.afterRhs, b.base.state.tick, ops.fst₂⟩, b.base.low.after,
        b.ty, valNumber b.val, b.base.low.dest, c3, fun rlo rhi =>
        binWideCode b.op b.ty rlo rhi ops.alo ops.ahi ops.blo ops.bhi⟩)
      ⟨ready, hwide, hadmits, bin_wide_makes ok opsOk notCmp, h3W⟩
  have wle : ops.afterRhs.work + charged ≤ b.base.low.after.work := tdOut.workLe
  have gw1 := opsOk.growsLhs.work
  have gw2 := opsOk.growsRhs.work
  rw [vEq]
  exact ⟨fst₃, charged, by omega, opsOk.reach c3 _ tdOut.reach, tdOut.stored⟩

/-- A word-sized binary operation simulates via `operands_reach` and `toDest_stored`. -/
private theorem bin_sim_narrow {width : Width} {b : BinStart width} (ok : BinStartOk b)
    (hsmall : b.ty.bytes width ≤ width.bytes)
    (hlow :
      (do
            let (c₁, a) ← atomOperand b.base.low.scope b.lhs
            let (c₂, bOp) ← atomOperand b.base.low.scope b.rhs
            let c₃ ←
              toDest b.base.low.scope.width (.scalar (binResult b.op b.ty)) b.base.low.dest fun t =>
                  binCode b.base.low.scope.width b.op b.ty t a bOp
            pure (seqs [.tick 1, c₁, c₂, c₃]))
          b.base.low.before =
        .ok (b.base.low.code, b.base.low.after)) :
    ∃ fuel,
      Finish b.base.run b.base.low.scope b.base.low.before b.base.chk.ty b.base.low.dest
        b.base.flatState (.value b.val b.base.state.tick)
        (Flat.exec b.base.run.flat fuel b.base.low.code b.base.flatState) := by
  obtain ⟨r1, m₁, h1Step⟩ := simBind_ok hlow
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
  have makes :
    ∀ t,
      Reaches b.base.run.flat (binCode width b.op b.ty t r1.2 r2.2) fst₂
        { fst₂ with
          frame :=
            fst₂.frame.set t
              (BitVec.ofNat width.bits ((binResult b.op b.ty).word width (valNumber b.val))) } :=
    fun t =>
    binCode_reaches ⟨b.base.run.flat, fst₂, b.op, b.ty, b.lhsVal, b.rhsVal, t, r1.2, r2.2, b.val⟩
      ⟨hsmall, ops.operands.first, ops.operands.second, ok.lhsLt, ok.rhsLt, ok.applied⟩
  have hResSmall : (binResult b.op b.ty).bytes width ≤ width.bytes := by
    rcases width.valid with hw | hw <;> cases b.op <;>
      simp [binResult, Scalar.bytes, Width.bytes, hw] <;>
      simpa [Scalar.bytes, Width.bytes, hw] using hsmall
  rw [← lowCode]
  refine
    ok.before.stores ok.chkTy ops.operands.fresh
      ⟨(simGrows_atomOperand h1Step.1).trans (simGrows_atomOperand h2Step.1),
        grows_toDest b.base.low.scope.width (.scalar (binResult b.op b.ty)) b.base.low.dest _ m₂ c₃
          b.base.low.after h3Step.1⟩
      (by simp) fun ready => ?_
  have h3W :
    toDest width (.scalar (binResult b.op b.ty)) b.base.low.dest
        (fun t => binCode width b.op b.ty t r1.2 r2.2) m₂ =
      .ok (c₃, b.base.low.after) := by
    have hScopeW := ok.before.inv.scopeWidth
    rw [hScopeW] at h3Step
    exact h3Step.1
  obtain ⟨fst₃, reach₃, stored⟩ :=
    toDest_stored ready (word := (binResult b.op b.ty).word width (valNumber b.val)) (v :=
      .scalar (binResult b.op b.ty) (valNumber b.val))
      ⟨by simp [Ty.admits, ok.valLt], by simp [wordOf, hResSmall], makes, h3W⟩
  rw [ok.valEq]
  exact ⟨fst₃, ops.seqCont c₃ fst₃ reach₃, stored⟩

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
  obtain ⟨fst₂, opsOk⟩ :=
    eval_wide_bin_ops (raw := ⟨c1, alo, ahi, m1, c2, blo, bhi, m2⟩) ok hty64 h1Step.1 h2Step.1
  by_cases hcmp : b.op = .eq ∨ b.op = .ne ∨ b.op = .lt ∨ b.op = .le
  · exact bin_sim_wide_cmp ok opsOk hcmp h2Step.2
  · have restArith :
      (do
            let code ←
              toDestWide b.base.low.scope.width (.scalar b.ty) b.base.low.dest fun rlo rhi =>
                  binWideCode b.op b.ty rlo rhi alo ahi blo bhi
            pure (seqs [.tick 1, c1, c2, code]))
          m2 =
        .ok (b.base.low.code, b.base.low.after) := by
      have hRest := h2Step.2
      cases hOp : b.op <;> simp only [hOp] at hcmp hRest ⊢
      all_goals
        first
        | exact hRest
        | exact absurd (by decide) hcmp
    exact bin_sim_wide_arith ok opsOk hcmp restArith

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
  obtain ⟨vEq, vLt⟩ := BinOp.apply_fits (vals := ⟨op, ty, x, y, val⟩) applied ltx lty
  let b : BinStart width := ⟨⟨run, low, chk, st, fst⟩, op, ty, lhs, rhs, x, y, val⟩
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
  flatState : Flat.State bits
  /-- the Flat operand holding the input word -/
  operand : Flat.Operand
  /-- the input scalar's natural value -/
  inputVal : Nat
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
  opWord :
    env.operand.eval env.flatState.frame = BitVec.ofNat width.bits (ty.word width env.inputVal)
  /-- the input value fits in `ty` -/
  xLt : env.inputVal < ty.size width
  /-- Core's unary operator yields `env.val` -/
  applied : op.apply width ty env.inputVal = some env.val

/-- Statement proved by `un_reaches` and its per-width helpers. -/
private def UnReachesGoal {width : Width} (env : UnExecState width.bits) (op : Core.UnOp)
    (ty : Scalar) : Prop :=
  env.val = .scalar (unResult op ty) (valNumber env.val) ∧
    valNumber env.val < (unResult op ty).size width ∧
    ∀ t,
      Reaches env.ctx (unMake width op ty env.operand t) env.flatState
        { env.flatState with
          frame :=
            env.flatState.frame.set t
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
  have wl : env.inputVal < 2 ^ 32 := by
    cases ty <;> simp [Scalar.size] at hx <;>
      first
      | omega
      | exact absurd rfl hty_ne.1
      | exact absurd rfl hty_ne.2
  obtain ⟨y, cw⟩ := Core.UnOp.conv_word ready.applied hx
  have hne_lt : y < 2 ^ 32 := by
    have lt := cw.lt
    cases target <;> simp [Scalar.size] at lt <;>
      first
      | omega
      | exact absurd rfl hout_ne.1
      | exact absurd rfl hout_ne.2
  have hyx : y = env.inputVal := by
    have wy := cw.word
    rcases word_w64_of_lt32 target y hne_lt with h1 | ⟨rfl, h1a, h1b⟩ <;>
      rcases word_w64_of_lt32 ty env.inputVal wl with h2 | ⟨rfl, h2a, h2b⟩
    · rw [h1, h2] at wy
      omega
    · rw [h1, h2b] at wy
      omega
    · rw [h1b, h2] at wy
      omega
    · rw [h1b, h2b] at wy
      omega
  refine
    ⟨by simp [unResult, cw.eq, valNumber], by simpa [unResult, cw.eq, valNumber] using cw.lt,
      fun t => ?_⟩
  have ha' : env.operand.eval env.flatState.frame = BitVec.ofNat 32 env.inputVal := by
    simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
  simp only [unMake, unResult, cw.eq, valNumber, show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl,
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
  have wl : env.inputVal < 2 ^ 32 := by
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
  have hmod32 : Scalar.word .w64 ty env.inputVal % 2 ^ 32 = env.inputVal := by
    rw [word_w64_mod32, Nat.mod_eq_of_lt wl]
  have ha' : env.operand.eval env.flatState.frame = BitVec.ofNat 32 env.inputVal := by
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
      refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
      simp only [Operand.eval_imm, ha', Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wl]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 256 < 2 ^ 32)),
        Nat.mod_eq_of_lt (by decide : 2 ^ 8 - 1 < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod, ←
        Nat.mod_mod_of_dvd (Scalar.word Width.w64 ty env.inputVal) (by decide : 256 ∣ 2 ^ 32),
        hmod32]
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
    have ha : env.operand.eval env.flatState.frame = BitVec.ofNat 32 env.inputVal := by
      simpa only [show (⟨32, .inl rfl⟩ : Width) = .w32 from rfl, word_w32_eq] using ready.opWord
    have hx := ready.xLt
    have h := ready.applied
    have e₃ :
      env.inputVal < 2 →
        BitVec.ofNat 32 env.inputVal ^^^ BitVec.ofNat 32 1 = BitVec.ofNat 32 (1 - env.inputVal) :=
      fun lt => by
      rcases (show env.inputVal = 0 ∨ env.inputVal = 1 by omega) with h0 | h0 <;> simp [h0]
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
              Reaches.bin_to ⟨t, _, _, _⟩
                (by
                  simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
                  first
                  | exact xor_mask (w := 32) (k := 8) (by omega) hx
                  | exact xor_mask (w := 32) (k := 32) (by omega) hx
                  | exact e₃ hx
                  | exact mask_ofNat (w := 32) env.inputVal 8 (by omega))⟩

/-- Wrapping conversions `.convW` on 64-bit targets satisfy `UnReachesGoal`. -/
private theorem un_reaches_w64_convW {env : UnExecState 64} {target ty : Scalar}
    (ready : UnReachesReady (width := ⟨64, .inr rfl⟩) env (.convW target) ty) :
    UnReachesGoal (width := ⟨64, .inr rfl⟩) env (.convW target) ty := by
  have ha : env.operand.eval env.flatState.frame = BitVec.ofNat 64 (ty.word .w64 env.inputVal) :=
    ready.opWord
  have hx := ready.xLt
  have h := ready.applied
  have wl : ty.word .w64 env.inputVal < 2 ^ 64 := Scalar.word_lt hx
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
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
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
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
    simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
    exact mask_ofNat (w := 64) _ 32 (by omega)
  · simp only [hvEq, unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Scalar.size,
      Scalar.signed, show 4 < 8 by decide, ↓reduceIte]
    refine (Reaches.mov (ctx := env.ctx) env.flatState t env.operand).seq ⟨2, ?_⟩
    have mod32 : ty.word .w64 env.inputVal % 2 ^ 32 = env.inputVal % 2 ^ 32 :=
      word_w64_mod32 ty env.inputVal
    rw [exec_canonOf_word (width := ⟨64, .inr rfl⟩) ⟨env.ctx, 0, _⟩ .i32 t (n :=
        env.inputVal % 2 ^ 32)
        (by simp [ha, Scalar.bytes, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), mod32])]
    simp [Frame.set_set, mod32]

/-- Unary operations other than `conv` and `convW` on `i32` for 64-bit targets satisfy
`UnReachesGoal`. -/
private theorem un_reaches_w64_i32 {env : UnExecState 64} {op : Core.UnOp}
    (ready : UnReachesReady (width := ⟨64, .inr rfl⟩) env op .i32)
    (hNotConv : (∀ t, op ≠ .conv t) ∧ (∀ t, op ≠ .convW t)) :
    UnReachesGoal (width := ⟨64, .inr rfl⟩) env op .i32 := by
  have ha :
    env.operand.eval env.flatState.frame = BitVec.ofNat 64 (Scalar.word .w64 .i32 env.inputVal) :=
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
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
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
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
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
    have hmov := Reaches.mov (ctx := env.ctx) env.flatState t env.operand
    rw [ha] at hmov
    simp only [Scalar.word, show env.inputVal < 2 ^ 31 by omega, ↓reduceIte] at hmov
    exact hmov

/-- Word-sized unary operations on 64-bit targets satisfy `UnReachesGoal`. -/
private theorem un_reaches_w64 {env : UnExecState 64} {op : Core.UnOp} {ty : Scalar}
    (ready : UnReachesReady (width := ⟨64, .inr rfl⟩) env op ty) :
    UnReachesGoal (width := ⟨64, .inr rfl⟩) env op ty := by
  cases op with
  | conv target =>
    obtain ⟨y, cw⟩ := Core.UnOp.conv_word ready.applied ready.xLt
    refine
      ⟨by simp [unResult, cw.eq, valNumber], by simpa [unResult, cw.eq, valNumber] using cw.lt,
        fun t => ?_⟩
    have h_wy : target.word ⟨64, .inr rfl⟩ y = ty.word ⟨64, .inr rfl⟩ env.inputVal := cw.word
    simp only [unMake, unResult, cw.eq, valNumber, h_wy]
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
      have ha : env.operand.eval env.flatState.frame = BitVec.ofNat 64 env.inputVal := by
        simpa [Scalar.word] using ready.opWord
      have hx := ready.xLt
      have h := ready.applied
      have e₃ :
        env.inputVal < 2 →
          BitVec.ofNat 64 env.inputVal ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (1 - env.inputVal) :=
        fun lt => by
        rcases (show env.inputVal = 0 ∨ env.inputVal = 1 by omega) with h0 | h0 <;> simp [h0]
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
                Reaches.bin_to ⟨t, _, _, _⟩
                  (by
                    simp only [Operand.eval_imm, ha, Flat.BinOp.eval]
                    first
                    | exact xor_mask (w := 64) (k := 64) (by omega) hx
                    | exact xor_mask (w := 64) (k := 8) (by omega) hx
                    | exact xor_mask (w := 64) (k := 32) (by omega) hx
                    | exact e₃ hx
                    | exact mask_ofNat (w := 64) env.inputVal 8 (by omega))⟩

/-- A unary operation of its type gives a scalar of its result type, whose word its code computes
from the operand's word. -/
private theorem un_reaches {width : Width} {env : UnExecState width.bits} {op : Core.UnOp}
    {ty : Scalar} (ready : UnReachesReady (width := width) env op ty) :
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

/-- Inputs for executing a pure two-word Flat branch into `(rlo, rhi)`. This is data. -/
private structure WidePairInput where
  /-- the 32-bit Flat execution context -/
  ctx : Flat.Ctx 32
  /-- allocator state before the pure builder -/
  allocBefore : Alloc
  /-- allocator state after the pure builder -/
  allocAfter : Alloc
  /-- statement returned by the builder -/
  code : Flat.Stmt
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
  hmc : (pure inp.branch : M Flat.Stmt) inp.allocBefore = .ok (inp.code, inp.allocAfter)
  /-- executing `inp.branch` yields `inp.fr'` -/
  hexec : execPure inp.fst₁.frame inp.branch = some inp.fr'
  /-- `inp.branch` writes only `inp.rlo` and `inp.rhi` -/
  hwrites : ∀ k, k ≠ inp.rlo → k ≠ inp.rhi → k ∉ pureWrites inp.branch
  /-- low slot holds `inp.val % 2 ^ 32` -/
  hrlo : inp.fr'.slots inp.rlo = BitVec.ofNat 32 (inp.val % 2 ^ 32)
  /-- high slot holds `inp.val / 2 ^ 32` -/
  hrhi : inp.fr'.slots inp.rhi = BitVec.ofNat 32 (inp.val / 2 ^ 32)

/-- A pure Flat branch that writes only `rlo` and `rhi` satisfies `WideOpStep`. -/
private theorem widePair_pure_exec (inp : WidePairInput) (ready : WidePairReady inp) :
    ∃ fst' charged,
      WideOpStep inp.ctx inp.allocBefore inp.allocAfter inp.code inp.rlo inp.rhi inp.val inp.fst₁
        fst' charged := by
  obtain ⟨hMc, hA⟩ := M.pure_ok.1 ready.hmc
  rw [← hMc, ← hA]
  exact
    ⟨{ inp.fst₁ with frame := inp.fr' }, 0, Nat.le_refl _, by omega,
      Reaches.of_execPure ready.hexec, fun k _ h1 h2 =>
      execPure_slots ready.hexec (ready.hwrites k h1 h2), execPure_dataAddr ready.hexec, rfl, rfl,
      rfl, ready.hrlo, ready.hrhi⟩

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

/-- Target slots and allocator states for a pure 64-bit unary builder on a 32-bit target. This is
data. -/
private structure WideUnTarget where
  /-- the 32-bit Flat execution context -/
  ctx : Flat.Ctx 32
  /-- allocator state after evaluating the operand -/
  mid : Alloc
  /-- allocator state before the pure builder -/
  allocBefore : Alloc
  /-- allocator state after the pure builder -/
  allocAfter : Alloc
  /-- low destination slot -/
  rlo : Nat
  /-- high destination slot -/
  rhi : Nat
  /-- starting 32-bit Flat state -/
  fst₁ : Flat.State 32
  /-- statement returned by the builder -/
  code : Flat.Stmt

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

/-- Moving a 64-bit operand pair `(alo, ahi)` into `(tgt.rlo, tgt.rhi)` satisfies `WideOpStep`. -/
private theorem un_ww_mov {tgt : WideUnTarget} {alo ahi : Flat.Operand} {x : Nat}
    (pair : WideUnPairReady tgt.mid alo ahi x tgt.fst₁)
    (bounds : WideDestBounds tgt.mid tgt.rlo tgt.rhi)
    (hmc :
      (pure (seqs [.mov tgt.rlo alo, .mov tgt.rhi ahi]) : M Flat.Stmt) tgt.allocBefore =
        .ok (tgt.code, tgt.allocAfter)) :
    ∃ fst' charged,
      WideOpStep tgt.ctx tgt.allocBefore tgt.allocAfter tgt.code tgt.rlo tgt.rhi x tgt.fst₁ fst'
        charged := by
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
    widePair_pure_exec
      ⟨tgt.ctx, tgt.allocBefore, tgt.allocAfter, tgt.code, branch, tgt.rlo, tgt.rhi, x, tgt.fst₁,
        f2⟩
      ⟨hmc, by simp only [execPure, seqs, Option.bind_some, Flat.Operand.eval, branch, f2, f1],
        fun k h1 h2 => by simp [branch, pureWrites, seqs, h1, h2], by
        dsimp only [f2, f1]
        simp only [Frame.set_slots, bounds.ne, ↓reduceIte]
        exact pair.lo, by simp only [f2, Frame.set_slots, ↓reduceIte, hahi1]⟩

/-- Bitwise complement of a 64-bit operand pair `(alo, ahi)` into `(tgt.rlo, tgt.rhi)` satisfies
`WideOpStep`. -/
private theorem un_ww_not {tgt : WideUnTarget} {alo ahi : Flat.Operand} {x : Nat}
    (pair : WideUnPairReady tgt.mid alo ahi x tgt.fst₁)
    (bounds : WideDestBounds tgt.mid tgt.rlo tgt.rhi)
    (hmc :
      (pure (seqs [.bin tgt.rlo .bxor alo (.imm u32Mask), .bin tgt.rhi .bxor ahi (.imm u32Mask)]) :
            M Flat.Stmt)
          tgt.allocBefore =
        .ok (tgt.code, tgt.allocAfter)) :
    ∃ fst' charged,
      WideOpStep tgt.ctx tgt.allocBefore tgt.allocAfter tgt.code tgt.rlo tgt.rhi (2 ^ 64 - 1 - x)
        tgt.fst₁ fst' charged := by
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
      ⟨tgt.ctx, tgt.allocBefore, tgt.allocAfter, tgt.code, branch, tgt.rlo, tgt.rhi, 2 ^ 64 - 1 - x,
        tgt.fst₁, f2⟩
      ⟨hmc, by simp only [execPure, seqs, Option.bind_some, Flat.Operand.eval, branch, f2, f1],
        fun k h1' h2' => by simp [branch, pureWrites, seqs, h1', h2'], by
        dsimp only [f2, f1]
        simp only [Frame.set_slots, bounds.ne, ↓reduceIte, Flat.BinOp.eval, pair.lo]
        exact h1, by
        dsimp only [f2]
        simp only [Frame.set_slots, ↓reduceIte, Flat.BinOp.eval, hahi1]
        exact h2⟩

/-- Named outcome of per-operator wide unary case analysis. This is proof-only evidence. -/
private structure WideUnCaseOut (u : UnSimCtx .w32) (mid : Alloc)
    (builder : Nat → Nat → M Flat.Stmt) (fst₁ : Flat.State 32) (n : Nat) : Prop where
  /-- Core result equals `.scalar (unResult u.op u.ty) n` -/
  valEq : u.val = .scalar (unResult u.op u.ty) n
  /-- `n` fits in `unResult u.op u.ty` -/
  nLt : n < (unResult u.op u.ty).size .w32
  /-- the builder satisfies `WideOpStep` for any fresh `(rlo, rhi)` -/
  makes :
    ∀ rlo rhi (a₀ a₁ : Alloc) mc,
      mid.nextSlot ≤ rlo →
        mid.nextSlot ≤ rhi →
        rlo < a₀.nextSlot →
        rhi < a₀.nextSlot →
        rlo ≠ rhi →
        builder rlo rhi a₀ = .ok (mc, a₁) →
        ∃ fst' charged, WideOpStep u.base.run.flat a₀ a₁ mc rlo rhi n fst₁ fst' charged

/-- Evaluated 64-bit operand pair for a wide-to-wide unary operation. This is proof-only
evidence. -/
private structure WwOperandReady (u : UnSimCtx .w32) (mid : Alloc) (alo ahi : Flat.Operand)
    (fst₁ : Flat.State 32) : Prop where
  /-- input scalar is 64-bit -/
  ty64 : u.ty = .u64 ∨ u.ty = .i64
  /-- result scalar is 64-bit -/
  out64 : unResult u.op u.ty = .u64 ∨ unResult u.op u.ty = .i64
  /-- low operand holds `u.inputVal % 2 ^ 32` -/
  halo : alo.eval fst₁.frame = BitVec.ofNat 32 (u.inputVal % 2 ^ 32)
  /-- high operand holds `u.inputVal / 2 ^ 32` -/
  hahi : ahi.eval fst₁.frame = BitVec.ofNat 32 (u.inputVal / 2 ^ 32)
  /-- high operand's slots lie below `mid.nextSlot` -/
  ahiB : ∀ m ∈ operandSlots ahi, m < mid.nextSlot

/-- Wrapping 64-bit-to-64-bit conversion preserves the numeric value `u.inputVal`. -/
private theorem un_ww_convW_val {u : UnSimCtx .w32} {target : Scalar} (ready : UnSimReady u)
    (hty64 : u.ty = .u64 ∨ u.ty = .i64) (hout64 : target = .u64 ∨ target = .i64)
    (hOp : u.op = .convW target) :
    u.val = .scalar target u.inputVal ∧ u.inputVal < target.size .w32 := by
  have lx64 : u.inputVal < 2 ^ 64 := by
    have lx := ready.argLt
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

/-- Non-wrapping 64-bit-to-64-bit conversion preserves the numeric value `u.inputVal`. -/
private theorem un_ww_conv_val {u : UnSimCtx .w32} {target : Scalar} (ready : UnSimReady u)
    (hty64 : u.ty = .u64 ∨ u.ty = .i64) (hout64 : target = .u64 ∨ target = .i64)
    (hOp : u.op = .conv target) :
    u.val = .scalar target u.inputVal ∧ u.inputVal < target.size .w32 := by
  have applied := ready.applied
  rw [hOp] at applied
  obtain ⟨y, cw⟩ := Core.UnOp.conv_word applied ready.argLt
  have hyx : y = u.inputVal := by
    have wy := cw.word
    rcases hty64 with h | h <;> rcases hout64 with ht | ht <;>
      ( rw [h, ht] at wy
        simpa [Scalar.word] using wy)
  subst hyx
  exact ⟨cw.eq, cw.lt⟩

/-- Bitwise-not on a 64-bit scalar produces `2 ^ 64 - 1 - u.inputVal`. -/
private theorem un_ww_not_val {u : UnSimCtx .w32} (ready : UnSimReady u)
    (hty64 : u.ty = .u64 ∨ u.ty = .i64) (hOp : u.op = .not) :
    u.val = .scalar (unResult u.op u.ty) (2 ^ 64 - 1 - u.inputVal) ∧
      2 ^ 64 - 1 - u.inputVal < (unResult u.op u.ty).size .w32 := by
  have lx := ready.argLt
  have applied := ready.applied
  rw [hOp] at applied
  rcases hty64 with h | h <;>
    ( rw [h] at applied lx
      simp only [Core.UnOp.apply, Option.some.injEq] at applied
      simp only [hOp, h, unResult, Scalar.size] at lx ⊢
      exact ⟨applied.symm, by omega⟩)

/-- Case analysis for wide-to-wide unary operations on 32-bit targets. -/
private theorem un_ww_opCase {u : UnSimCtx .w32} {mid : Alloc} {alo ahi : Flat.Operand}
    {fst₁ : Flat.State 32} (ready : UnSimReady u) (ops : WwOperandReady u mid alo ahi fst₁) :
    ∃ n, WideUnCaseOut u mid (unWwBuilder u.op alo ahi) fst₁ n := by
  have lx64 : u.inputVal < 2 ^ 64 := by
    have lx := ready.argLt
    rcases ops.ty64 with h | h <;> simpa [h, Scalar.size] using lx
  have applied := ready.applied
  have hout64 := ops.out64
  have hPair : WideUnPairReady mid alo ahi u.inputVal fst₁ := ⟨lx64, ops.halo, ops.hahi, ops.ahiB⟩
  cases hOp : u.op with
  | not =>
    have hv := un_ww_not_val ready ops.ty64 hOp
    exact
      ⟨2 ^ 64 - 1 - u.inputVal, hv.1, hv.2, fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc =>
        un_ww_not (tgt := ⟨u.base.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) hPair ⟨hrlo_ge, hrNe⟩
          (by simpa [unWwBuilder] using hmc)⟩
  | toU64 =>
    rw [hOp] at applied
    rcases ops.ty64 with h | h <;>
      ( rw [h] at applied
        simp only [Core.UnOp.apply, Option.some.injEq] at applied)
    all_goals
      exact
        ⟨u.inputVal, by
          rw [hOp, unResult]
          exact applied.symm, by
          simp [hOp, unResult, Scalar.size]
          omega, fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc =>
          un_ww_mov (tgt := ⟨u.base.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) hPair
            ⟨hrlo_ge, hrNe⟩ (by simpa [unWwBuilder] using hmc)⟩
  | conv target =>
    rw [hOp] at hout64
    simp only [unResult] at hout64
    have h_eq := un_ww_conv_val ready ops.ty64 hout64 hOp
    exact
      ⟨u.inputVal, by
        rw [hOp, unResult]
        exact h_eq.1, by
        rw [hOp, unResult]
        exact h_eq.2, fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc =>
        un_ww_mov (tgt := ⟨u.base.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) hPair ⟨hrlo_ge, hrNe⟩
          (by simpa [unWwBuilder] using hmc)⟩
  | convW target =>
    rw [hOp] at hout64
    simp only [unResult] at hout64
    have h_eq := un_ww_convW_val ready ops.ty64 hout64 hOp
    exact
      ⟨u.inputVal, by
        rw [hOp, unResult]
        exact h_eq.1, by
        rw [hOp, unResult]
        exact h_eq.2, fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc =>
        un_ww_mov (tgt := ⟨u.base.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) hPair ⟨hrlo_ge, hrNe⟩
          (by simpa [unWwBuilder] using hmc)⟩
  | toU8
  | toU8W
  | toUsize =>
    exfalso
    rw [hOp] at hout64
    rcases hout64 with h | h <;> simp [unResult] at h

/-- A wide-to-wide unary operation on a 32-bit target simulates. -/
private theorem un_sim_ww (u : UnSimCtx .w32) (ready : UnSimReady u)
    (hIn : Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32) :
    ∃ fuel,
      Finish u.base.run u.base.low.scope u.base.low.before u.base.chk.ty u.base.low.dest
        u.base.flatState (.value u.val u.base.state.tick)
        (Flat.exec u.base.run.flat fuel u.base.low.code u.base.flatState) := by
  have hInS : u.base.low.scope.width.bytes < u.ty.bytes u.base.low.scope.width := by
    simpa only [ready.before.inv.scopeWidth] using hIn
  have hOutS :
    u.base.low.scope.width.bytes < (unResult u.op u.ty).bytes u.base.low.scope.width := by
    simpa only [ready.before.inv.scopeWidth] using hOut
  have hlow := ready.before.lowered
  simp only [lowerExp_un, Millipede.Lower.lowerUn, hInS, ↓reduceIte] at hlow
  obtain ⟨wideRes, mid, hWideStep⟩ := simBind_ok hlow
  obtain ⟨wideCode, alo, ahi⟩ := wideRes
  have hRestOk :
    (do
          let c₂ ←
            toDestWide u.base.low.scope.width (.scalar (unResult u.op u.ty)) u.base.low.dest
                (unWwBuilder u.op alo ahi)
          pure (seqs [.tick 1, wideCode, c₂]))
        mid =
      .ok (u.base.low.code, u.base.low.after) := by
    have rest := hWideStep.2
    cases hOp : u.op <;> simp only [hOp, unResult] at hOutS rest <;>
      simp only [hOutS, ↓reduceIte] at rest <;>
      exact rest
  obtain ⟨c₂, m₂, h2Step⟩ := simBind_ok hRestOk
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨fst₁, wAtom⟩ :=
    atomWide_word_out (query :=
      ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
          { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
        mid, u.arg, wideCode, alo, ahi, u.ty, u.inputVal⟩)
      ready.before.inv.tick hWideStep.1 ready.argEval hIn
  have gBuilder : ∀ rlo rhi, Grows (unWwBuilder u.op alo ahi rlo rhi) := fun _ _ => by
    cases u.op <;> exact grows_pure _
  rw [← lowCode]
  refine
    ready.before.storesCharged ready.chkTy wAtom.fresh
      ⟨simGrows_atomWide hWideStep.1,
        grows_toDestWide (.scalar (unResult u.op u.ty)) u.base.low.dest (unWwBuilder u.op alo ahi)
          gBuilder mid c₂ u.base.low.after h2Step.1⟩
      (by simp) fun sReady => ?_
  have h2W :
    toDestWide .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unWwBuilder u.op alo ahi) mid =
      .ok (c₂, u.base.low.after) := by
    simpa only [ready.before.inv.scopeWidth] using h2Step.1
  obtain ⟨n, hCase⟩ :=
    un_ww_opCase (alo := alo) (fst₁ := fst₁) ready
      ⟨(width_w32_of_wide hIn).2, (width_w32_of_wide hOut).2, by simpa [Width.w32] using wAtom.lo,
        by simpa [Width.w32] using wAtom.hi, fun m hm =>
        atomWide_below ready.before.inv.tick ready.argEval hWideStep.1 m (by simp [hm])⟩
  rw [hCase.valEq]
  obtain ⟨fst₂, charged, tdOut⟩ :=
    toDestWide_stored_view (req :=
      ⟨⟨u.base.run, u.base.low.scope, mid, u.base.state.tick, fst₁⟩, u.base.low.after,
        unResult u.op u.ty, n, u.base.low.dest, c₂, unWwBuilder u.op alo ahi⟩)
      ⟨sReady, hOut, by simp [Ty.admits, hCase.nLt], hCase.makes, h2W⟩
  exact
    ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) tdOut.workLe, wAtom.reach.seq tdOut.reach,
      tdOut.stored⟩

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

/-- Outcome proved by the per-operator helpers of `un_sim_wn`. This is proof-only evidence. -/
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

/-- Evaluated low word of a 64-bit operand for wide-to-narrow unary operations. This is proof-only
evidence. -/
private structure WnOperandReady (u : UnSimCtx .w32) (alo : Flat.Operand) (fst₁ : Flat.State 32) :
    Prop where
  /-- input scalar is 64-bit -/
  ty64 : u.ty = .u64 ∨ u.ty = .i64
  /-- result scalar is not 64-bit -/
  outNarrow : unResult u.op u.ty ≠ .u64 ∧ unResult u.op u.ty ≠ .i64
  /-- low operand holds `u.inputVal % 2 ^ 32` -/
  halo : alo.eval fst₁.frame = BitVec.ofNat 32 (u.inputVal % 2 ^ 32)

/-- Evaluated operand context for wide-to-narrow unary case analysis. This is data. -/
private structure WnEvalCtx where
  /-- wide unary operation context -/
  ctx : UnSimCtx .w32
  /-- lowered low-word operand -/
  alo : Flat.Operand
  /-- 32-bit Flat state after operand evaluation -/
  fst₁ : Flat.State 32

/-- Wide-to-narrow `.conv` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_conv {ec : WnEvalCtx} {target : Scalar} (ready : UnSimReady ec.ctx)
    (ops : WnOperandReady ec.ctx ec.alo ec.fst₁) (hOp : ec.ctx.op = .conv target) :
    ∃ n, UnWnCaseOut ec.ctx ec.alo ec.fst₁ n := by
  have lx64 : ec.ctx.inputVal < 2 ^ 64 := by
    have lx := ready.argLt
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

/-- Wide-to-narrow `.convW .u8` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_convW_u8 {ec : WnEvalCtx} (ready : UnSimReady ec.ctx)
    (ops : WnOperandReady ec.ctx ec.alo ec.fst₁) (hOp : ec.ctx.op = .convW .u8) :
    ∃ n, UnWnCaseOut ec.ctx ec.alo ec.fst₁ n := by
  have lx64 : ec.ctx.inputVal < 2 ^ 64 := by
    have lx := ready.argLt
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
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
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
    refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
    simp only [Operand.eval_imm]
    erw [mask_lo_255 ops.halo]
    congr 1
    simp only [Bool.true_and]
    split <;> omega

/-- Wide-to-narrow `.convW` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_convW {ec : WnEvalCtx} {target : Scalar} (ready : UnSimReady ec.ctx)
    (ops : WnOperandReady ec.ctx ec.alo ec.fst₁) (hOp : ec.ctx.op = .convW target) :
    ∃ n, UnWnCaseOut ec.ctx ec.alo ec.fst₁ n := by
  have lx64 : ec.ctx.inputVal < 2 ^ 64 := by
    have lx := ready.argLt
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

/-- Wide-to-narrow `.toU8` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_toU8 {u : UnSimCtx .w32} {alo : Flat.Operand} {fst₁ : Flat.State 32}
    (ready : UnSimReady u) (ops : WnOperandReady u alo fst₁) (hOp : u.op = .toU8) :
    ∃ n, UnWnCaseOut u alo fst₁ n := by
  have applied := ready.applied
  rw [hOp] at applied
  have halo := ops.halo
  rcases ops.ty64 with h | h <;>
    ( rw [h] at applied
      simp only [Core.UnOp.apply] at applied
      split at applied <;> (try cases applied))
  all_goals
    rename_i hfit
    have hlt : u.inputVal < 256 := by omega
    have hvEq : u.val = _ := (Option.some.inj applied).symm
    refine
      ⟨u.inputVal, by
        rw [hOp, unResult]
        exact hvEq, by
        rw [hOp, unResult]
        exact hlt, fun t => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : u.inputVal < 2 ^ 32)] at halo
    simp only [hOp, unWnMake, unResult, word_w32_eq]
    exact reaches_mov_of halo

/-- Wide-to-narrow `.toUsize` case on 32-bit targets satisfies `UnWnCaseOut`. -/
private theorem un_wn_toUsize {u : UnSimCtx .w32} {alo : Flat.Operand} {fst₁ : Flat.State 32}
    (ready : UnSimReady u) (ops : WnOperandReady u alo fst₁) (hOp : u.op = .toUsize) :
    ∃ n, UnWnCaseOut u alo fst₁ n := by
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
    have hlt' : u.inputVal < 2 ^ 32 := by
      simp [Width.max, Width.w32] at hfit
      omega
    refine
      ⟨u.inputVal, by
        rw [hOp, unResult]
        exact hvEq, by simpa [hOp, unResult, Scalar.size, Width.w32] using hlt', fun t => ?_⟩
    rw [Nat.mod_eq_of_lt hlt'] at halo
    simp only [hOp, unWnMake, unResult, word_w32_eq]
    exact reaches_mov_of halo

/-- Case analysis for wide-to-narrow unary operations on 32-bit targets. -/
private theorem un_wn_opCase {u : UnSimCtx .w32} {alo : Flat.Operand} {fst₁ : Flat.State 32}
    (ready : UnSimReady u) (ops : WnOperandReady u alo fst₁) : ∃ n, UnWnCaseOut u alo fst₁ n := by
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
        ⟨u.inputVal % 256, by
          rw [hOp, unResult]
          exact applied.symm, by
          rw [hOp, unResult]
          exact Nat.mod_lt _ (by decide), fun t => ?_⟩
      simp only [hOp, unWnMake, unResult, word_w32_eq]
      refine Reaches.bin_to ⟨t, _, _, _⟩ ?_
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
private theorem un_sim_wn (u : UnSimCtx .w32) (ready : UnSimReady u)
    (hIn : Width.w32.bytes < u.ty.bytes .w32)
    (hOut : ¬Width.w32.bytes < (unResult u.op u.ty).bytes .w32) :
    ∃ fuel,
      Finish u.base.run u.base.low.scope u.base.low.before u.base.chk.ty u.base.low.dest
        u.base.flatState (.value u.val u.base.state.tick)
        (Flat.exec u.base.run.flat fuel u.base.low.code u.base.flatState) := by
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
  have hInS : u.base.low.scope.width.bytes < u.ty.bytes u.base.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hIn
  dsimp only at hlow
  simp only [hInS, ↓reduceIte] at hlow
  obtain ⟨wideRes, mid, hWideStep⟩ := simBind_ok hlow
  obtain ⟨wideCode, alo, ahi⟩ := wideRes
  have rest := hWideStep.2
  have hRestOk :
    (do
          let c₂ ← toDest .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unWnMake u.op alo)
          pure (seqs [.tick 1, wideCode, c₂]))
        mid =
      .ok (u.base.low.code, u.base.low.after) := by
    have hScopeW := ready.before.inv.scopeWidth
    cases hOp : u.op <;> simp only [hOp, unResult] at hOut rest <;> rw [hScopeW] at rest <;>
      simp only [hOut, ↓reduceIte] at rest <;>
      exact rest
  obtain ⟨c₂, m₂, h2Step⟩ := simBind_ok hRestOk
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨fst₁, wAtom⟩ :=
    atomWide_word_out (query :=
      ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
          { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
        mid, u.arg, wideCode, alo, ahi, u.ty, u.inputVal⟩)
      ready.before.inv.tick hWideStep.1 ready.argEval hIn
  rw [← lowCode]
  refine
    ready.before.stores ready.chkTy wAtom.fresh
      ⟨simGrows_atomWide hWideStep.1,
        grows_toDest .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unWnMake u.op alo) _ _ _
          h2Step.1⟩
      (by simp) fun sReady => ?_
  obtain ⟨n, hCase⟩ :=
    un_wn_opCase (alo := alo) (fst₁ := fst₁) ready
      ⟨hty64, hout_ne, by simpa [Width.w32] using wAtom.lo⟩
  rw [hCase.valEq]
  obtain ⟨fst₂, reach₂, stored⟩ :=
    toDest_stored sReady (word := (unResult u.op u.ty).word .w32 n) (v :=
      .scalar (unResult u.op u.ty) n)
      ⟨by simp [Ty.admits, hCase.valLt], by simp [wordOf, Nat.le_of_not_lt hOut], hCase.makes,
        h2Step.1⟩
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

/-- Zero-extending a 32-bit operand `a` into `(tgt.rlo, tgt.rhi)` satisfies `WideOpStep`. -/
private theorem un_nw_zero {tgt : WideUnTarget} {a : Flat.Operand} {n : Nat}
    (inp : ZeroExtReady a n tgt.fst₁) (hrNe : tgt.rlo ≠ tgt.rhi)
    (hmc :
      (pure (seqs [.mov tgt.rlo a, .mov tgt.rhi (.imm 0)]) : M Flat.Stmt) tgt.allocBefore =
        .ok (tgt.code, tgt.allocAfter)) :
    ∃ fst' charged,
      WideOpStep tgt.ctx tgt.allocBefore tgt.allocAfter tgt.code tgt.rlo tgt.rhi n tgt.fst₁ fst'
        charged := by
  let branch := seqs [.mov tgt.rlo a, .mov tgt.rhi (.imm 0)]
  let f1 := tgt.fst₁.frame.set tgt.rlo (a.eval tgt.fst₁.frame)
  let f2 := f1.set tgt.rhi 0#32
  exact
    widePair_pure_exec
      ⟨tgt.ctx, tgt.allocBefore, tgt.allocAfter, tgt.code, branch, tgt.rlo, tgt.rhi, n, tgt.fst₁,
        f2⟩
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
`WideOpStep`. -/
private theorem un_nw_sign {tgt : WideUnTarget} {a : Flat.Operand} {x n : Nat}
    (inp : SignExtReady tgt.mid a x n tgt.fst₁) (bounds : WideDestBounds tgt.mid tgt.rlo tgt.rhi)
    (hmc :
      (pure (seqs [.mov tgt.rlo a, .bin tgt.rhi .sar a (.imm 31)]) : M Flat.Stmt) tgt.allocBefore =
        .ok (tgt.code, tgt.allocAfter)) :
    ∃ fst' charged,
      WideOpStep tgt.ctx tgt.allocBefore tgt.allocAfter tgt.code tgt.rlo tgt.rhi n tgt.fst₁ fst'
        charged := by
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
    widePair_pure_exec
      ⟨tgt.ctx, tgt.allocBefore, tgt.allocAfter, tgt.code, branch, tgt.rlo, tgt.rhi, n, tgt.fst₁,
        f2⟩
      ⟨hmc, by simp only [execPure, seqs, Option.bind_some, Flat.Operand.eval, branch, f2, f1],
        fun k h1' h2' => by simp [branch, pureWrites, seqs, h1', h2'], by
        simp only [f2, f1, Frame.set_slots, bounds.ne, ↓reduceIte, hnmod]
        exact inp.word, by
        dsimp only [f2, Flat.Frame.set]
        rw [ha1]
        simpa [↓reduceIte, Flat.BinOp.eval] using hsar⟩

/-- Evaluated 32-bit operand for narrow-to-wide unary operations. This is proof-only evidence. -/
private structure NwOperandReady (u : UnSimCtx .w32) (mid : Alloc) (a : Flat.Operand)
    (fst₁ : Flat.State 32) : Prop where
  /-- input scalar fits in 4 bytes -/
  tySmall : u.ty.bytes .w32 ≤ 4
  /-- result scalar is 64-bit -/
  out64 : unResult u.op u.ty = .u64 ∨ unResult u.op u.ty = .i64
  /-- operand holds `u.inputVal` as a 32-bit word -/
  word : a.eval fst₁.frame = BitVec.ofNat 32 u.inputVal
  /-- operand's slots lie below `mid.nextSlot` -/
  below : ∀ m ∈ operandSlots a, m < mid.nextSlot

/-- Evaluated operand context for narrow-to-wide unary case analysis. This is data. -/
private structure NwEvalCtx where
  /-- wide unary operation context -/
  ctx : UnSimCtx .w32
  /-- allocator state after operand evaluation -/
  mid : Alloc
  /-- lowered 32-bit operand -/
  operand : Flat.Operand
  /-- 32-bit Flat state after operand evaluation -/
  fst₁ : Flat.State 32

/-- Narrow-to-wide `.conv` and `.convW` cases on 32-bit targets satisfy `WideUnCaseOut`. -/
private theorem un_nw_conv {ec : NwEvalCtx} {target : Scalar} (ready : UnSimReady ec.ctx)
    (ops : NwOperandReady ec.ctx ec.mid ec.operand ec.fst₁)
    (hOp : ec.ctx.op = .conv target ∨ ec.ctx.op = .convW target) :
    ∃ n, WideUnCaseOut ec.ctx ec.mid (unNwBuilder ec.ctx.op ec.ctx.ty ec.operand) ec.fst₁ n := by
  have lx32 : ec.ctx.inputVal < 2 ^ 32 := by
    have lx := ready.argLt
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
        .scalar target
          (Scalar.ofInt .w32 target (Scalar.toInt .w32 ec.ctx.ty ec.ctx.inputVal)) := by
      first
      | ( simp only [Core.UnOp.apply] at applied
          split at applied <;> (try cases applied)
          exact (Option.some.inj applied).symm)
      | ( simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true] at applied
          split at applied <;> (try cases applied)
          exact (Option.some.inj applied).symm)
    obtain ⟨n, hOut⟩ := un_narrow_to_wide_val ⟨hout64, hty_ne, ready.argLt, hv⟩
    refine
      ⟨n, by
        rw [hOp, unResult]
        exact hOut.valEq, by
        rw [hOp, unResult]
        exact hOut.nLt, fun rlo rhi a₀ a₁ mc hrlo_ge h1 h2 h3 hrNe hmc => ?_⟩
    rcases hOut.cases with ⟨hI32, hnx⟩ | ⟨hne, rfl, hx32⟩
    · exact
        un_nw_sign (tgt := ⟨ec.ctx.base.run.flat, ec.mid, a₀, a₁, rlo, rhi, ec.fst₁, mc⟩)
          ⟨lx32, hnx, ops.word, ops.below⟩ ⟨hrlo_ge, hrNe⟩
          (by simpa [hOp, unNwBuilder, hI32] using hmc)
    · exact
        un_nw_zero (tgt := ⟨ec.ctx.base.run.flat, ec.mid, a₀, a₁, rlo, rhi, ec.fst₁, mc⟩)
          ⟨hx32, ops.word⟩ hrNe (by simpa [hOp, unNwBuilder, hne] using hmc)

/-- Case analysis for narrow-to-wide unary operations on 32-bit targets. -/
private theorem un_nw_opCase {u : UnSimCtx .w32} {mid : Alloc} {a : Flat.Operand}
    {fst₁ : Flat.State 32} (ready : UnSimReady u) (ops : NwOperandReady u mid a fst₁) :
    ∃ n, WideUnCaseOut u mid (unNwBuilder u.op u.ty a) fst₁ n := by
  have lx32 : u.inputVal < 2 ^ 32 := by
    have lx := ready.argLt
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
        ⟨u.inputVal, by
          rw [hOp, unResult]
          exact applied.symm, by
          simp [hOp, unResult, Scalar.size]
          omega, fun rlo rhi a₀ a₁ mc h1 h2 h3 h4 hrNe hmc =>
          un_nw_zero (tgt := ⟨u.base.run.flat, mid, a₀, a₁, rlo, rhi, fst₁, mc⟩) ⟨lx32, ops.word⟩
            hrNe (by simpa [unNwBuilder] using hmc)⟩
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
private theorem atomOperand_slots_below {width : Width} {q : AtomWordQuery width}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (hOp : atomOperand q.invCtx.scope q.atom q.invCtx.alloc = .ok ((q.code, q.operand), q.after)) :
    ∀ m ∈ operandSlots q.operand, m < q.after.nextSlot := by
  intro m hm
  cases hOpKind : q.operand with
  | imm _ => simp [hOpKind, operandSlots] at hm
  | slot k =>
    simp only [hOpKind, operandSlots, List.mem_singleton] at hm
    subst hm
    have hOpSlot :
      atomOperand q.invCtx.scope q.atom q.invCtx.alloc = .ok ((q.code, .slot m), q.after) := by
      rw [← hOpKind]
      exact hOp
    exact atomOperand_below inv ⟨q.atom, q.code, m, q.after⟩ hOpSlot

/-- Unpacked components of a narrow-to-wide unary lowering. This is data. -/
private structure UnNwLowered where
  /-- lowered operand statement and operand -/
  opRes : Flat.Stmt × Flat.Operand
  /-- allocator state after `atomOperand` -/
  mid : Alloc
  /-- lowered `toDestWide` statement -/
  destCode : Flat.Stmt

/-- Proof obligations for `UnNwLowered`. This is proof-only evidence. -/
private structure UnNwLoweredOk (u : UnSimCtx .w32) (l : UnNwLowered) : Prop where
  /-- operand lowering succeeds -/
  opOk : atomOperand u.base.low.scope u.arg u.base.low.before = .ok (l.opRes, l.mid)
  /-- destination lowering succeeds at `.w32` -/
  destOk :
    toDestWide .w32 (.scalar (unResult u.op u.ty)) u.base.low.dest (unNwBuilder u.op u.ty l.opRes.2)
        l.mid =
      .ok (l.destCode, u.base.low.after)
  /-- full code equals the tick, operand, and destination sequence -/
  codeEq : seqs [.tick 1, l.opRes.1, l.destCode] = u.base.low.code

/-- A narrow-to-wide unary lowering decomposes into `atomOperand` and `toDestWide` steps. -/
private theorem un_nw_unpack (u : UnSimCtx .w32) (ready : UnSimReady u)
    (hIn : ¬Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32) :
    ∃ l : UnNwLowered, UnNwLoweredOk u l := by
  have hlow := ready.before.lowered
  rw [lowerExp_un] at hlow
  delta Millipede.Lower.lowerUn at hlow
  have hInS : ¬u.base.low.scope.width.bytes < u.ty.bytes u.base.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hIn
  have hOutS :
    u.base.low.scope.width.bytes < (unResult u.op u.ty).bytes u.base.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hOut
  dsimp only at hlow
  simp only [hInS, ↓reduceIte] at hlow
  obtain ⟨opRes, mid, hOpStep⟩ := simBind_ok hlow
  have hRestOk :
    (do
          let c₂ ←
            toDestWide u.base.low.scope.width (.scalar (unResult u.op u.ty)) u.base.low.dest
                (unNwBuilder u.op u.ty opRes.2)
          pure (seqs [.tick 1, opRes.1, c₂]))
        mid =
      .ok (u.base.low.code, u.base.low.after) := by
    have rest := hOpStep.2
    cases hOp : u.op <;> simp only [hOp, unResult] at hOutS rest <;>
      simp only [hOutS, ↓reduceIte] at rest <;>
      exact rest
  obtain ⟨c₂, m₂, h2Step⟩ := simBind_ok hRestOk
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  have hScopeW := ready.before.inv.scopeWidth
  rw [hScopeW] at h2Step
  exact ⟨⟨opRes, mid, c₂⟩, hOpStep.1, h2Step.1, lowCode⟩

/-- A narrow-to-wide unary operation on a 32-bit target simulates. -/
private theorem un_sim_nw (u : UnSimCtx .w32) (ready : UnSimReady u)
    (hIn : ¬Width.w32.bytes < u.ty.bytes .w32)
    (hOut : Width.w32.bytes < (unResult u.op u.ty).bytes .w32) :
    ∃ fuel,
      Finish u.base.run u.base.low.scope u.base.low.before u.base.chk.ty u.base.low.dest
        u.base.flatState (.value u.val u.base.state.tick)
        (Flat.exec u.base.run.flat fuel u.base.low.code u.base.flatState) := by
  obtain ⟨l, lOk⟩ := un_nw_unpack u ready hIn hOut
  have lowCode := lOk.codeEq
  simp only [seqs] at lowCode
  obtain ⟨fst₁, wOp⟩ :=
    atomOperand_word_view
      ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
          { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
        l.mid, u.arg, l.opRes.1, l.opRes.2, u.ty, u.inputVal⟩
      ready.before.inv.tick lOk.opOk ready.argEval
  have gBuilder : ∀ rlo rhi, Grows (unNwBuilder u.op u.ty l.opRes.2 rlo rhi) := fun _ _ => by
    cases u.op <;>
      first
      | exact grows_pure _
      | (by_cases h : u.ty == .i32 <;> simp [unNwBuilder, h, grows_pure])
  rw [← lowCode]
  refine
    ready.before.storesCharged ready.chkTy wOp.fresh
      ⟨simGrows_atomOperand lOk.opOk,
        grows_toDestWide (.scalar (unResult u.op u.ty)) u.base.low.dest
          (unNwBuilder u.op u.ty l.opRes.2) gBuilder _ _ _ lOk.destOk⟩
      (by simp) fun sReady => ?_
  have aw32 : l.opRes.2.eval fst₁.frame = BitVec.ofNat 32 u.inputVal := by
    have h0 := wOp.word
    rw [word_w32_eq] at h0
    exact h0
  obtain ⟨n, hCase⟩ :=
    un_nw_opCase ready
      ⟨Nat.le_of_not_lt hIn, (width_w32_of_wide hOut).2, aw32,
        atomOperand_slots_below (q :=
          ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
              { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
            l.mid, u.arg, l.opRes.1, l.opRes.2, u.ty, u.inputVal⟩)
          ready.before.inv.tick lOk.opOk⟩
  rw [hCase.valEq]
  obtain ⟨fst₂, charged, tdOut⟩ :=
    toDestWide_stored_view (req :=
      ⟨⟨u.base.run, u.base.low.scope, l.mid, u.base.state.tick, fst₁⟩, u.base.low.after,
        unResult u.op u.ty, n, u.base.low.dest, l.destCode, unNwBuilder u.op u.ty l.opRes.2⟩)
      ⟨sReady, hOut, by simp [Ty.admits, hCase.nLt], hCase.makes, lOk.destOk⟩
  exact
    ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) tdOut.workLe, wOp.reach.seq tdOut.reach,
      tdOut.stored⟩

/-- A narrow-to-narrow unary operation simulates via `un_reaches` and `toDest_stored`. -/
private theorem un_sim_nn {width : Width} {u : UnSimCtx width} (ready : UnSimReady u)
    (inSmall : u.ty.bytes width ≤ width.bytes)
    (outSmall : (unResult u.op u.ty).bytes width ≤ width.bytes) :
    ∃ fuel,
      Finish u.base.run u.base.low.scope u.base.low.before u.base.chk.ty u.base.low.dest
        u.base.flatState (.value u.val u.base.state.tick)
        (Flat.exec u.base.run.flat fuel u.base.low.code u.base.flatState) := by
  have hInS : ¬u.base.low.scope.width.bytes < u.ty.bytes u.base.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact Nat.not_lt.2 inSmall
  have hOutS :
    ¬u.base.low.scope.width.bytes < (unResult u.op u.ty).bytes u.base.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact Nat.not_lt.2 outSmall
  have hlow := ready.before.lowered
  rw [lowerExp_un] at hlow
  delta Millipede.Lower.lowerUn at hlow
  dsimp only at hlow
  simp only [hInS, ↓reduceIte] at hlow
  obtain ⟨opRes, mid, hOpStep⟩ := simBind_ok hlow
  have rest := hOpStep.2
  have hRestOk :
    (do
          let c₂ ←
            toDest u.base.low.scope.width (.scalar (unResult u.op u.ty)) u.base.low.dest
                (unMake u.base.low.scope.width u.op u.ty opRes.2)
          pure (seqs [.tick 1, opRes.1, c₂]))
        mid =
      .ok (u.base.low.code, u.base.low.after) := by
    cases hOp : u.op <;> simp only [hOp, unResult] at hOutS rest <;>
      simp only [hOutS, ↓reduceIte] at rest <;>
      exact rest
  obtain ⟨c₂, m₂, h2Step⟩ := simBind_ok hRestOk
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 h2Step.2
  subst hAfter
  simp only [seqs] at lowCode
  obtain ⟨fst₁, wOp⟩ :=
    atomOperand_word_view
      ⟨⟨u.base.run, u.base.low.scope, u.base.low.before, u.base.state.tick,
          { u.base.flatState with cost := u.base.flatState.cost + 1 }⟩,
        mid, u.arg, opRes.1, opRes.2, u.ty, u.inputVal⟩
      ready.before.inv.tick hOpStep.1 ready.argEval
  obtain ⟨vEq, vLt, makes⟩ :=
    un_reaches (env := ⟨u.base.run.flat, fst₁, opRes.2, u.inputVal, u.val⟩) (op := u.op) (ty :=
      u.ty) ⟨inSmall, outSmall, wOp.word, ready.argLt, ready.applied⟩
  have hvEq : u.val = .scalar (unResult u.op u.ty) (valNumber u.val) := vEq
  rw [← lowCode]
  refine
    ready.before.stores ready.chkTy wOp.fresh
      ⟨simGrows_atomOperand hOpStep.1,
        grows_toDest u.base.low.scope.width (.scalar (unResult u.op u.ty)) u.base.low.dest
          (unMake u.base.low.scope.width u.op u.ty opRes.2) _ _ _ h2Step.1⟩
      (by simp) fun sReady => ?_
  have h2W :
    toDest width (.scalar (unResult u.op u.ty)) u.base.low.dest (unMake width u.op u.ty opRes.2)
        mid =
      .ok (c₂, u.base.low.after) := by
    have hScopeW := ready.before.inv.scopeWidth
    rw [hScopeW] at h2Step
    exact h2Step.1
  obtain ⟨fst₂, reach₂, stored⟩ :=
    toDest_stored sReady (word := (unResult u.op u.ty).word width (valNumber u.val)) (v :=
      .scalar (unResult u.op u.ty) (valNumber u.val))
      ⟨by simp [Ty.admits, vLt], by simp [wordOf, outSmall], makes, h2W⟩
  rw [hvEq]
  exact ⟨fst₂, wOp.reach.seq reach₂, stored⟩

/-- A unary operation simulates by computing the Core result and storing it via `toDest`. -/
public theorem un_sim (width : Width) (op : Core.UnOp) (ty : Scalar) (arg : Atom) :
    ExpSim width (.un op ty arg) := by
  intro run low chk st fst out before eval
  have chkTy := un_sim_chkTy (ctx := ⟨run, low, chk, st, fst⟩) before
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  cases hx : arg.evalScalar width st.cells ty with
  | none => simp [hx] at eval
  | some
    x =>
    obtain ⟨val, applied, hout_eq⟩ := Option.map_eq_some_iff.1 (by simpa [hx] using eval)
    subst hout_eq
    have vx := Atom.evalScalar_eval hx
    have lx := before.inv.tick.atom_lt vx
    let ctx : UnSimCtx width := ⟨⟨run, low, chk, st, fst⟩, op, ty, arg, x, val⟩
    have ready : UnSimReady ctx := ⟨before, chkTy, vx, lx, applied⟩
    by_cases hIn : width.bytes < ty.bytes width <;>
      by_cases hOut : width.bytes < (unResult op ty).bytes width
    · obtain ⟨rfl, -⟩ := width_w32_of_wide hIn
      exact un_sim_ww ctx ready hIn hOut
    · obtain ⟨rfl, -⟩ := width_w32_of_wide hIn
      exact un_sim_wn ctx ready hIn hOut
    · obtain ⟨rfl, -⟩ := width_w32_of_wide hOut
      exact un_sim_nw ctx ready hIn hOut
    · exact un_sim_nn ready (Nat.le_of_not_lt hIn) (Nat.le_of_not_lt hOut)

end Millipede.Lower.Sim
