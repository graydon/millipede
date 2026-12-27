module

public import Millipede.Link.Compose
public import Millipede.Compile.LowerCorrect

/-!
# From Core to the machine for one function

`core_realises` proves that the machine code of a compiled Core function realises the function's
Core meaning, in the sense of `RealisesCore`: from every entry under the C convention whose
memory represents the Core arguments, the machine returns, or ends the process on the way, with
an outcome that represents the Core result. It joins `Lower.Statement` with `flat_realises`, so
it rests on `Lower.Statement` and the target's `SelectCorrect`, and it assumes, as they do,
that the function's callees realise their meanings.

The two statements meet at the memory a call sees. Lower's view is the caller's memory, in which
no region covers the stack below the caller, and Flat runs on that memory with the bytes of the
callee's data block taken from the machine, which `Backend.withMachineBlock` gives. The block lies in
the callee's stack, which the caller's memory does not cover, so the two memories agree at every
address the caller's memory covers. `callView_congr` and `Represents.of_agree` show that what
Lower reads and promises depends only on those addresses.
-/

namespace Millipede.Link

open Millipede.Lower

/-! ## Memory that agrees where it is accessible -/

/-- An address a region of a memory covers, which is an address one byte of may be read. -/
public theorem Memory.readable_one {mem : Memory} {addr : Nat} :
    mem.readable addr 1 = (mem.regions.any fun region => region.contains addr) := by
  simp [Memory.readable]

/-- Each byte of a readable run is readable. -/
theorem Memory.readable_of_readable {mem : Memory} {addr count i : Nat}
    (readable : mem.readable addr count = true) (lt : i < count) :
    mem.readable (addr + i) 1 = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at readable
  simpa [Memory.readable] using readable i lt

/-- Two memories agree where the first is accessible: they have the same regions, and the same
byte at every address a region covers. This is proof-only evidence. -/
public structure AgreeAccessible (mem mem' : Memory) : Prop where
  /-- the same regions -/
  regions : mem'.regions = mem.regions
  /-- the same byte at every readable address -/
  bytes : ∀ addr, mem.readable addr 1 = true → mem'.bytes addr = mem.bytes addr

public theorem AgreeAccessible.readable {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (addr count : Nat) : mem'.readable addr count = mem.readable addr count := by
  simp [Memory.readable, agree.regions]

public theorem AgreeAccessible.writable {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (addr count : Nat) : mem'.writable addr count = mem.writable addr count := by
  simp [Memory.writable, agree.regions]

/-- Reading accessible bytes gives the same bytes from either memory. -/
public theorem AgreeAccessible.readBytes {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    {addr count : Nat} (readable : mem.readable addr count = true) :
    mem'.readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes, List.map_inj_left, List.mem_range]
  intro i lt
  exact agree.bytes _ (Memory.readable_of_readable readable lt)

/-- Whether memory holds bytes as a span says is the same in two memories that agree where the
first is accessible: when the span's access fails both say no, and otherwise its bytes agree. -/
public theorem AgreeAccessible.holdsBytes {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (addr : Nat) (bytes : List UInt8) (exclusive : Bool) :
    Lower.holdsBytes mem' addr bytes exclusive = Lower.holdsBytes mem addr bytes exclusive := by
  unfold Lower.holdsBytes
  cases exclusive with
  | false =>
    cases readable : mem.readable addr bytes.length
    · simp [agree.readable, readable]
    · simp [agree.readable, readable, agree.readBytes readable]
  | true =>
    cases writable : mem.writable addr bytes.length
    · simp [agree.writable, writable]
    · simp [agree.writable, writable, agree.readBytes (Memory.readable_of_writable writable)]

public theorem AgreeAccessible.paramView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (width : Core.Width) (cls : ParamClass) (ty : Core.Ty) (v : Core.Val) (words : List Nat) :
    Lower.paramView width mem' cls ty v words = Lower.paramView width mem cls ty v words := by
  unfold Lower.paramView
  split <;> simp only [agree.holdsBytes]

public theorem AgreeAccessible.argsView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (width : Core.Width) :
    ∀ (classes : List ParamClass) (tys : List Core.Ty) (vals : List Core.Val) (words : List Nat),
      Lower.argsView width mem' classes tys vals words =
        Lower.argsView width mem classes tys vals words
  | [], [], [], [] => rfl
  | [], [], [], _ :: _ => rfl
  | cls :: classes, ty :: tys, v :: vals, words => by
    simp only [Lower.argsView, agree.paramView, agree.argsView width classes tys vals]
  | [], _ :: _, _, _ => by simp [Lower.argsView]
  | [], [], _ :: _, _ => by simp [Lower.argsView]
  | _ :: _, [], _, _ => by simp [Lower.argsView]
  | _ :: _, _ :: _, [], _ => by simp [Lower.argsView]

/-- What a call's input shows is the same in two memories that agree where the first is
accessible. -/
public theorem AgreeAccessible.callView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (width : Core.Width) (sig : Core.Sig) (conv : Convention) (vals : List Core.Val)
    (words : List Nat) :
    Lower.callView width sig conv vals words mem' =
      Lower.callView width sig conv vals words mem := by
  simp only [Lower.callView, agree.argsView, agree.writable]

/-- What a call promises about its outcome against one memory it promises against another with
the same regions and the same bytes outside the free stack, because its promise about the bytes
it does not change speaks only of addresses outside the free stack. -/
public theorem Represents.of_agree {free : Nat → Bool} {mem mem' : Memory}
    (regions : mem'.regions = mem.regions)
    (outside : ∀ addr, free addr = false → mem'.bytes addr = mem.bytes addr) {width : Core.Width}
    {sig : Core.Sig} {conv : Convention} {words : List Nat} {spans : List Span}
    {result : Core.CallResult} {out : CallOutcome width.bits}
    (represents : Lower.Represents width free sig conv words mem' spans result out) :
    Lower.Represents width free sig conv words mem spans result out
    where
  world := represents.world
  result := represents.result
  finals := represents.finals
  untouched := by
    obtain ⟨sameRegions, keeps⟩ := represents.untouched
    exact
      ⟨sameRegions.trans regions, fun addr notFree apart => by
        rw [keeps addr notFree apart, outside addr notFree]⟩

/-! ## The convention a compiled function keeps -/

private theorem lowerFn_header {width : Core.Width} {f : Core.Fn} {flatFn : Flat.Fn}
    (lowered : Lower.lowerFn width f = .ok flatFn) :
    flatFn.name = f.name ∧
      flatFn.hiddenResult = Lower.Convention.hiddenOf width f.sig ∧
      flatFn.hiddenCalls = Lower.hiddenCalls width f.body := by
  simp only [Lower.lowerFn, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at lowered
  split at lowered; rotate_left 1; · cases lowered
  split at lowered; · cases lowered
  cases lowered; exact ⟨rfl, rfl, rfl⟩

/-- `lower` keeps a function's name. -/
public theorem lowerFn_name {width : Core.Width} {f : Core.Fn} {flatFn : Flat.Fn}
    (lowered : Lower.lowerFn width f = .ok flatFn) : flatFn.name = f.name :=
  (lowerFn_header lowered).1

/-- `lower` records whether a function's result goes through a hidden pointer and the symbols its
body calls at a signature whose result does. -/
public theorem lowerFn_hidden {width : Core.Width} {f : Core.Fn} {flatFn : Flat.Fn}
    (lowered : Lower.lowerFn width f = .ok flatFn) :
    flatFn.hiddenResult = Lower.Convention.hiddenOf width f.sig ∧
      flatFn.hiddenCalls = Lower.hiddenCalls width f.body :=
  (lowerFn_header lowered).2

private theorem runFn_header {R : Type} [DecidableEq R] [Repr R] [Inhabited R]
    {conv : Backend.RegConv R} {fn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc R)} {wordBits : Nat}
    (ok : Backend.runFn conv wordBits fn = .ok allocated) :
    allocated.name = fn.name ∧
      allocated.dataBytes = fn.dataBytes ∧
      allocated.hiddenResult = fn.hiddenResult ∧ allocated.hiddenCalls = fn.hiddenCalls := by
  simp only [Backend.runFn, bind, Except.bind, pure, Except.pure] at ok
  split at ok; · cases ok
  split at ok; · cases ok
  rename_i allocatedOk
  split at ok; · cases ok
  cases ok
  simp only [Backend.checkAlloc, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at allocatedOk
  split at allocatedOk; · cases allocatedOk
  split at allocatedOk; · cases allocatedOk
  split at allocatedOk; · cases allocatedOk
  cases allocatedOk
  have h := Backend.Opt.optimise_header (Backend.passes conv wordBits) (Backend.branchFn fn)
  exact
    ⟨congrArg Lin.Fn.name h, congrArg Lin.Fn.dataBytes h, congrArg Lin.Fn.hiddenResult h,
      congrArg Lin.Fn.hiddenCalls h⟩

/-- The backend keeps a function's name and the size of its data block. -/
public theorem runFn_keeps {R : Type} [DecidableEq R] [Repr R] [Inhabited R] {conv : Backend.RegConv R}
    {fn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc R)} {wordBits : Nat}
    (ok : Backend.runFn conv wordBits fn = .ok allocated) :
    allocated.name = fn.name ∧ allocated.dataBytes = fn.dataBytes :=
  ⟨(runFn_header ok).1, (runFn_header ok).2.1⟩

/-- The backend keeps whether a result goes through a hidden pointer and the hidden calls. -/
public theorem runFn_hidden {R : Type} [DecidableEq R] [Repr R] [Inhabited R] {conv : Backend.RegConv R}
    {fn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc R)} {wordBits : Nat}
    (ok : Backend.runFn conv wordBits fn = .ok allocated) :
    allocated.hiddenResult = fn.hiddenResult ∧ allocated.hiddenCalls = fn.hiddenCalls :=
  (runFn_header ok).2.2

/-- The code of a compiled function takes its words as a function of its signature does: through a
hidden result pointer exactly when the signature's result goes through one. -/
theorem hiddenResult_of_compiled {L : LinkTarget} {f : Core.Fn} {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc L.Reg)} {env : L.Env} {placement : Backend.Placement}
    (lowered : Lower.lowerFn L.width f = .ok flatFn)
    (compiled : FlatCompiled flatFn allocated env placement) :
    allocated.hiddenResult = Lower.Convention.hiddenOf L.width f.sig :=
  (runFn_hidden compiled.backend).1.trans (lowerFn_hidden lowered).1

/-! ## The chain -/

/-- The stack a call from `sp` may use, the `need` bytes below its return address, which is
the free stack of `Lower.Realises` for the call. -/
@[expose] public def callStack (L : LinkTarget) (sp : BitVec L.wordBits) (need : Nat) : Nat → Bool :=
  Backend.inRange (sp.toNat + L.retBytes - need) need

/-- The Flat context in which the compiled functions run on the machine `env`, with the calls
meaning `calls`. -/
@[expose] public def flatCtx (L : LinkTarget) (env : L.Env) (calls : CallEnv L.wordBits) : Flat.Ctx L.wordBits :=
  { env := calls, oracle := L.oracle env, syscalls := L.syscalls env }

/-- The code at `addr` realises the Core meaning `core` of a function with signature `sig`, using
`need` bytes of stack and, when `cost` at the call's Core arguments is a number, at most that many
instructions: from every entry under the C convention with the code pieces `code` in place and no
byte undefined, whose memory, as Lin views it with the call's stack hidden, represents the Core
arguments, and for which the Core call gives back a result, the machine returns with an outcome
that represents the result, or ends the process on the way, and its stack pointer stays within the
call's stack. This is a `Prop`. -/
@[expose] public def RealisesCoreAt (L : LinkTarget) (hbits : L.width.bits = L.wordBits) (env : L.Env)
    (code : List Backend.CodePiece) (addr need : Nat) (cost : List Core.Val → Option Nat)
    (sig : Core.Sig) (core : Core.FnMeaning) : Prop :=
  ∀ (entry : L.State) (sp retAddr : BitVec L.wordBits) (args : List (BitVec L.wordBits))
    (linMem : Memory) (hidden : Nat → Bool) (conv : Convention) (vals : List Core.Val)
    (result : Core.CallResult),
    L.CodeIn env (L.mem entry) code →
      L.EntryOk addr (Lower.Convention.hiddenOf L.width sig) args retAddr need entry sp →
      Backend.MemView linMem (L.mem entry) (fun a => hidden a || callStack L sp need a) →
      (∀ addr, L.undef entry addr = false) →
      Convention.ofSig L.width sig = .ok conv →
      (callView L.width sig conv vals (args.map BitVec.toNat) linMem).represents = true →
      core vals (L.world entry) = some result →
      ∃ (outcome : CallOutcome L.wordBits) (steps : Nat) (final : L.State),
        Lower.Represents L.width (callStack L sp need) sig conv (args.map BitVec.toNat) linMem
            (callView L.width sig conv vals (args.map BitVec.toNat) linMem).spans result
            (hbits ▸ outcome) ∧
          L.stepN env steps entry = some final ∧
          (L.ExitOk entry sp retAddr need hidden outcome final ∨ L.ExitedEarly outcome final) ∧
          L.SpWithin env entry steps (sp.toNat + L.retBytes - need) (sp.toNat + L.retBytes) ∧
          ∀ bound, cost vals = some bound → steps ≤ bound

/-- The code at `addr` realises the Core meaning `core` as `RealisesCoreAt` says, within a cost
that is the same for every call. -/
public abbrev RealisesCore (L : LinkTarget) (hbits : L.width.bits = L.wordBits) (env : L.Env)
    (code : List Backend.CodePiece) (addr need : Nat) (cost : Option Nat) (sig : Core.Sig)
    (core : Core.FnMeaning) : Prop :=
  RealisesCoreAt L hbits env code addr need (fun _ => cost) sig core

/-- How one Core function was compiled and placed, and what `Lower.Statement` assumes of it at
every entry: lowered to `flatFn`, compiled from there as `FlatCompiled` says, and, for every
aligned entry with room for its stack and no wrap of the address space, its data block placed and its callees, C functions and
system calls meeting `Lower.Premises`. This is proof-only evidence. -/
public structure CoreCompiled {L : LinkTarget} (hbits : L.width.bits = L.wordBits) (core : Core.Ctx)
    (f : Core.Fn) (flatFn : Flat.Fn) (allocated : Lin.Fn (Lin.Loc L.Reg)) (env : L.Env)
    (placement : Backend.Placement) (calls : CallEnv L.wordBits) : Prop where
  /-- `lower` accepts the function -/
  lowered : Lower.lowerFn L.width f = .ok flatFn
  /-- the stages after `lower` accept it and its bytes are placed -/
  compiled : FlatCompiled flatFn allocated env placement
  /-- the premises of `Lower.Statement` hold at every entry -/
  premises :
    ∀ sp : BitVec L.wordBits,
      (sp.toNat + L.retBytes) % 16 = 0 →
        L.stackNeed placement allocated ≤ sp.toNat →
        sp.toNat + L.retBytes < 2 ^ L.wordBits →
        Lower.Premises L.width core
          { env := hbits ▸ calls, oracle := L.oracle env, syscalls := L.syscalls env } f flatFn
          (L.dataAddrAt (L.frameOf allocated) sp) (callStack L sp (L.stackNeed placement allocated))

/-- A frame's data block lies inside the stack the frame occupies. -/
theorem Frame.data_le_stackBytes {R : Type} (frame : Backend.Frame R) :
    frame.dataOffset + frame.dataBytes ≤ frame.stackBytes := by
  simp only [Backend.Frame.stackBytes, Backend.Frame.rbpOffset, Backend.Frame.bodyBytes,
    Backend.roundUp16]
  omega

/-- The stack a compiled function needs holds its own frame. -/
public theorem stackBytes_le_stackNeed (L : LinkTarget) (placement : Backend.Placement)
    (fn : Lin.Fn (Lin.Loc L.Reg)) : (L.frameOf fn).stackBytes ≤ L.stackNeed placement fn :=
  Nat.le_add_right _ _

/-- The data block of a call lies in the call's stack. -/
public theorem dataBlock_in_callStack {L : LinkTarget} {frame : Backend.Frame L.Reg}
    {sp : BitVec L.wordBits} {need : Nat} (fits : frame.stackBytes ≤ need) (room : need ≤ sp.toNat)
    {addr : Nat} (above : L.dataAddrAt frame sp ≤ addr)
    (below : addr < L.dataAddrAt frame sp + frame.dataBytes) : callStack L sp need addr = true := by
  have inside := Frame.data_le_stackBytes frame
  simp only [Backend.SelTarget.dataAddrAt] at above below
  simp only [callStack, Backend.inRange, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The data block of a call ends below `2 ^ 64`, under the saved registers and the return
address of its frame. -/
public theorem dataBlock_below {L : LinkTarget} {frame : Backend.Frame L.Reg} {sp : BitVec L.wordBits}
    {need : Nat} (fits : frame.stackBytes ≤ need) (room : need ≤ sp.toNat)
    (noWrap : sp.toNat + L.retBytes < 2 ^ L.wordBits) :
    L.dataAddrAt frame sp + frame.dataBytes ≤ 2 ^ L.wordBits := by
  have := frame.data_below_saved
  simp only [Backend.SelTarget.dataAddrAt, Backend.Frame.stackBytes, Backend.Frame.rbpOffset] at *
  omega

/-- Machine words read back as numbers and made words again are the words. -/
public theorem map_ofNat_toNat {wordBits : Nat} :
    ∀ args : List (BitVec wordBits), (args.map BitVec.toNat).map (BitVec.ofNat wordBits) = args
  | [] => rfl
  | _ :: rest => by simp [map_ofNat_toNat rest]

/-- Transporting a `CallOutcome` across a width equality keeps its `world`. -/
public theorem cast_outcome_world {a b : Nat} (h : a = b) (o : CallOutcome a) :
    (h ▸ o).world = o.world := by
  cases h; rfl

/-- Transporting a `CallOutcome` across a width equality keeps its `mem`. -/
public theorem cast_outcome_mem {a b : Nat} (h : a = b) (o : CallOutcome a) :
    (h ▸ o).mem = o.mem := by
  cases h; rfl

/-- Transporting a value back and forth across an equality is the identity. -/
public theorem cast_symm_cast {α : Nat → Type} {a b : Nat} (h : a = b) (x : α b) :
    (h ▸ (h.symm ▸ x) : α b) = x := by
  cases h; rfl

/-- Transporting a value forth and back across an equality is the identity. -/
public theorem cast_cast_symm {α : Nat → Type} {a b : Nat} (h : a = b) (x : α a) :
    (h.symm ▸ (h ▸ x) : α a) = x := by
  cases h; rfl

/-- Transporting a list of bitvectors across a width equality keeps their `toNat` values. -/
public theorem cast_map_toNat {a b : Nat} (h : a = b) (xs : List (BitVec b)) :
    (h.symm ▸ xs).map BitVec.toNat = xs.map BitVec.toNat := by
  cases h; rfl

/-- Equal transported `CallOutcome.results` give equal `results`. -/
public theorem cast_outcome_results_inj {a b : Nat} (h : a = b) {o₁ o₂ : CallOutcome b}
    (eq : (h.symm ▸ o₁).results = (h.symm ▸ o₂).results) : o₁.results = o₂.results := by
  cases h; exact eq

/-- Numbers read from machine words are below `2 ^ wordBits`. -/
public theorem map_toNat_lt {wordBits : Nat} (args : List (BitVec wordBits)) :
    ∀ word ∈ args.map BitVec.toNat, word < 2 ^ wordBits := by
  intro word member
  obtain ⟨arg, -, rfl⟩ := List.mem_map.mp member
  exact arg.isLt

/-- The machine code of a compiled Core function realises the function's Core meaning within a cost
at each call's arguments, when the machine runs the code as the Flat function runs, within that
cost, from every Flat run that charges at most `Lower.tickBoundAt` at those arguments. `Lower.Statement`, applied to the caller's memory
with the data block's bytes taken from the machine, gives a Flat run that represents the Core
result, and `machine` gives a machine run that ends as that Flat run does. The two memories differ
only in the data block, which lies in the call's stack, where the caller's memory has no region. -/
public theorem core_realises_of_flat {L : LinkTarget} (lower : Lower.Statement)
    (hbits : L.width.bits = L.wordBits) {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc L.Reg)} {env : L.Env} {placement : Backend.Placement}
    {calls : CallEnv L.wordBits} {cost : List Core.Val → Option Nat}
    (compiled : CoreCompiled hbits core f flatFn allocated env placement calls)
    (machine :
      ∀ (vals : List Core.Val) (entry : L.State) (sp retAddr : BitVec L.wordBits)
        (args : List (BitVec L.wordBits)) (linMem : Memory) (hidden : Nat → Bool)
        (out : CallOutcome L.wordBits) (fuel flatCost : Nat),
        L.CodeIn env (L.mem entry) placement.code →
          L.EntryOk placement.codeBase allocated.hiddenResult args retAddr
            (L.stackNeed placement allocated) entry sp →
          Backend.MemView linMem (L.mem entry)
            (fun a =>
              hidden a ||
                Backend.inRange (sp.toNat + L.retBytes - L.stackNeed placement allocated)
                  (L.stackNeed placement allocated) a) →
          (∀ addr, L.undef entry addr = false) →
          flatFn.run (flatCtx L env calls) fuel (L.dataAddrAt (L.frameOf allocated) sp)
              (L.world entry) args
              (Backend.withMachineBlock linMem (L.mem entry) (L.dataAddrAt (L.frameOf allocated) sp)
                (L.frameOf allocated).dataBytes) =
            .returned ⟨out, flatCost⟩ →
          flatCost ≤ Lower.tickBoundAt L.width f flatFn vals →
          ∃ (steps : Nat) (final : L.State),
            L.stepN env steps entry = some final ∧
              (L.ExitOk entry sp retAddr (L.stackNeed placement allocated) hidden out final ∨
                L.ExitedEarly out final) ∧
              L.SpWithin env entry steps (sp.toNat + L.retBytes - L.stackNeed placement allocated)
                (sp.toNat + L.retBytes) ∧
              ∀ bound, cost vals = some bound → steps ≤ bound) :
    RealisesCoreAt L hbits env placement.code placement.codeBase (L.stackNeed placement allocated)
      cost f.sig (f.meaning core) := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents coreReturns
  -- the frame, the data block and the memory Flat runs on
  let need : Nat := L.stackNeed placement allocated
  let frame : Backend.Frame L.Reg := L.frameOf allocated
  let dataAddr : Nat := L.dataAddrAt frame sp
  let flatMem : Memory := Backend.withMachineBlock linMem (L.mem entry) dataAddr frame.dataBytes
  have inBlock :
    ∀ addr, dataAddr ≤ addr → addr < dataAddr + frame.dataBytes → callStack L sp need addr = true :=
    fun _ =>
    dataBlock_in_callStack (stackBytes_le_stackNeed L placement allocated) entryOk.stackRoom.1
  -- an address outside the call's stack is outside the block, where the memories agree
  have outside :
    ∀ addr, callStack L sp need addr = false → flatMem.bytes addr = linMem.bytes addr := by
    intro addr notFree
    have notBlock : ¬(dataAddr ≤ addr ∧ addr < dataAddr + frame.dataBytes) := fun ⟨above, below⟩ =>
      by simp [inBlock addr above below] at notFree
    simp only [flatMem, Backend.withMachineBlock, ite_eq_right notBlock]
  -- an address the caller's memory covers is outside the call's stack
  have notStack : ∀ addr, linMem.readable addr 1 = true → callStack L sp need addr = false := by
    intro addr readable
    have hiddenNot := (view.readable addr readable).2
    simp only [Bool.or_eq_false_iff] at hiddenNot
    exact hiddenNot.2
  have agree : AgreeAccessible linMem flatMem :=
    { regions := rfl, bytes := fun addr readable => outside addr (notStack addr readable) }
  have sameView := agree.callView L.width f.sig conv vals (args.map BitVec.toNat)
  have noRegion :
    ∀ addr,
      callStack L sp need addr = true →
        (flatMem.regions.any fun region => region.contains addr) = false := by
    intro addr free
    cases covered : flatMem.regions.any fun region => region.contains addr
    · rfl
    · have readable : linMem.readable addr 1 = true := by
        rw [Memory.readable_one]; exact covered
      simp [notStack addr readable] at free
  -- lower gives a Flat run whose outcome represents the Core result
  have premises := compiled.premises sp entryOk.aligned entryOk.stackRoom.1 entryOk.noWrap
  obtain ⟨out, ⟨fuel, flatCost, ran, flatCostLe⟩, outRepresents⟩ :=
    lower L.width core { env := hbits ▸ calls, oracle := L.oracle env, syscalls := L.syscalls env }
      f flatFn dataAddr (callStack L sp need) compiled.lowered premises conv convOk vals
      (L.world entry) result (args.map BitVec.toNat) flatMem
      (by
        rw [hbits]; exact map_toNat_lt args)
      (by
        rw [sameView]; exact represents)
      noRegion coreReturns
  have ran' :
    flatFn.run (flatCtx L env calls) fuel dataAddr (L.world entry) args flatMem =
      .returned ⟨hbits ▸ out, flatCost⟩ := by
    have step :
      ∀ {w : Nat} (h : w = L.wordBits) (out : CallOutcome w),
        flatFn.run { env := h ▸ calls, oracle := L.oracle env, syscalls := L.syscalls env } fuel
              dataAddr (L.world entry) ((args.map BitVec.toNat).map (BitVec.ofNat w)) flatMem =
            .returned ⟨out, flatCost⟩ →
          flatFn.run (flatCtx L env calls) fuel dataAddr (L.world entry) args flatMem =
            .returned ⟨h ▸ out, flatCost⟩ := by
      rintro _ rfl out hrun; simpa [flatCtx, map_ofNat_toNat args] using hrun
    exact step hbits out ran
  -- selection gives a machine run that ends as the Flat run does
  obtain ⟨steps, final, stepped, exit, within, stepsLe⟩ :=
    machine vals entry sp retAddr args linMem hidden (hbits ▸ out) fuel flatCost codeIn
      (hiddenResult_of_compiled compiled.lowered compiled.compiled ▸ entryOk) view defined ran'
      flatCostLe
  rw [sameView] at outRepresents
  refine ⟨hbits ▸ out, steps, final, ?_, stepped, exit, within, stepsLe⟩
  have hrep := Represents.of_agree (mem := linMem) (mem' := flatMem) rfl outside outRepresents
  rwa [cast_cast_symm hbits out]

/-- The machine code of a compiled Core function realises the function's Core meaning, when the
symbols it calls realise theirs. It is `core_realises_of_flat` with the machine run `flat_realises`
gives. -/
public theorem core_realises {L : LinkTarget} (proved : L.Facts) (lower : Lower.Statement)
    {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn} {allocated : Lin.Fn (Lin.Loc L.Reg)}
    {env : L.Env} {placement : Backend.Placement} {calls : CallEnv L.wordBits}
    (compiled :
      CoreCompiled (L.width_bits proved.wordBits_eq) core f flatFn allocated env placement calls)
    (callees :
      L.CalleesRealise env placement calls (Backend.callSyms allocated.code)
        allocated.hiddenCalls) :
    RealisesCore L (L.width_bits proved.wordBits_eq) env placement.code placement.codeBase
      (L.stackNeed placement allocated) none f.sig (f.meaning core) :=
  core_realises_of_flat lower (L.width_bits proved.wordBits_eq) compiled
    fun _ entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined ran _ =>
    let ⟨steps, final, stepped, exit, within⟩ :=
      flat_realises proved compiled.compiled callees entry sp retAddr args linMem hidden out codeIn
        entryOk view defined ⟨fuel, ⟨out, flatCost⟩, ran, rfl⟩
    ⟨steps, final, stepped, exit, within, fun _ none => by cases none⟩

end Millipede.Link
