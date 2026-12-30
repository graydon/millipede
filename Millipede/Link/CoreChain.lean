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

/-- Two memories that agree where the first is accessible have identical readability. -/
public theorem AgreeAccessible.readable {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (addr count : Nat) : mem'.readable addr count = mem.readable addr count := by
  simp [Memory.readable, agree.regions]

/-- Two memories that agree where the first is accessible have identical writability. -/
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

/-- Inputs of a single parameter view in `Lower.paramView`. This is data. -/
public structure ParamViewInput where
  /-- target word width -/
  width : Core.Width
  /-- calling-convention class of the parameter -/
  cls : ParamClass
  /-- Core type of the parameter -/
  ty : Core.Ty
  /-- Core argument value -/
  val : Core.Val
  /-- machine words passed for the parameter -/
  words : List Nat

/-- A parameter's view is the same in two memories that agree where the first is accessible. -/
public theorem AgreeAccessible.paramView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (input : ParamViewInput) :
    Lower.paramView input.width mem' input.cls input.ty input.val input.words =
      Lower.paramView input.width mem input.cls input.ty input.val input.words := by
  unfold Lower.paramView
  split <;> simp only [agree.holdsBytes]

/-- The view of a list of arguments is the same in two memories that agree where the first is
accessible. -/
public theorem AgreeAccessible.argsView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (width : Core.Width) :
    ∀ (classes : List ParamClass) (tys : List Core.Ty) (vals : List Core.Val) (words : List Nat),
      Lower.argsView width mem' classes tys vals words =
        Lower.argsView width mem classes tys vals words
  | [], [], [], [] => rfl
  | [], [], [], _ :: _ => rfl
  | cls :: classes, ty :: tys, v :: vals, words => by
    simp only [Lower.argsView,
      agree.paramView ⟨width, cls, ty, v, words.take (ParamClass.wordCount cls)⟩,
      agree.argsView width classes tys vals]
  | [], _ :: _, _, _ => by simp [Lower.argsView]
  | [], [], _ :: _, _ => by simp [Lower.argsView]
  | _ :: _, [], _, _ => by simp [Lower.argsView]
  | _ :: _, _ :: _, [], _ => by simp [Lower.argsView]

/-- Inputs of a call view in `Lower.callView` apart from memory. This is data. -/
public structure CallViewInput where
  /-- target word width -/
  width : Core.Width
  /-- callee signature -/
  sig : Core.Sig
  /-- calling convention for `sig` -/
  conv : Convention
  /-- Core argument values -/
  vals : List Core.Val
  /-- machine words passed for the call -/
  words : List Nat

/-- What a call's input shows is the same in two memories that agree where the first is
accessible. -/
public theorem AgreeAccessible.callView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (input : CallViewInput) :
    Lower.callView input.width input.sig input.conv input.vals input.words mem' =
      Lower.callView input.width input.sig input.conv input.vals input.words mem := by
  simp only [Lower.callView, agree.argsView, agree.writable]

/-- Two memories share their regions and every byte outside `free`. This is proof-only
evidence. -/
public structure AgreeOutside (free : Nat → Bool) (mem mem' : Memory) : Prop where
  /-- the two memories have the same regions -/
  regions : mem'.regions = mem.regions
  /-- the two memories hold the same byte at every address outside `free` -/
  outside : ∀ addr, free addr = false → mem'.bytes addr = mem.bytes addr

/-- The width, signature, convention, argument words, argument spans, Core result, and machine
outcome of one call compared by `Lower.Represents`. This is data. -/
public structure RepresentsCall where
  /-- target word width -/
  width : Core.Width
  /-- callee signature -/
  sig : Core.Sig
  /-- calling convention -/
  conv : Convention
  /-- argument words -/
  words : List Nat
  /-- argument spans in memory -/
  spans : List Span
  /-- Core call result -/
  result : Core.CallResult
  /-- machine call outcome -/
  out : CallOutcome width.bits

/-- What a call promises about its outcome against one memory it promises against another with
the same regions and the same bytes outside the free stack, because its promise about the bytes
it does not change speaks only of addresses outside the free stack. -/
public theorem Represents.of_agree {free : Nat → Bool} {mem mem' : Memory}
    (agree : AgreeOutside free mem mem') (call : RepresentsCall)
    (represents :
      Lower.Represents call.width free call.sig call.conv call.words mem' call.spans call.result
        call.out) :
    Lower.Represents call.width free call.sig call.conv call.words mem call.spans call.result
      call.out := by
  refine ⟨represents.world, represents.result, represents.finals, ?_⟩
  obtain ⟨sameRegions, keeps⟩ := represents.untouched
  exact
    ⟨sameRegions.trans agree.regions, fun addr notFree apart => by
      rw [keeps addr notFree apart, agree.outside addr notFree]⟩

/-! ## The convention a compiled function keeps -/

/-- `lowerFn` preserves a function's name, hidden-result flag, and hidden-call list. -/
private theorem lowerFn_header {width : Core.Width} {f : Core.Fn} {flatFn : Flat.Fn}
    (lowered : Lower.lowerFn width f = .ok flatFn) :
    flatFn.name = f.name ∧
      flatFn.hiddenResult = Lower.Convention.hiddenOf width f.sig ∧
      flatFn.hiddenCalls = Lower.hiddenCalls width f.body := by
  simp only [Lower.lowerFn, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at lowered
  split at lowered
  rotate_left 1
  · cases lowered
  split at lowered
  · cases lowered
  cases lowered
  exact ⟨rfl, rfl, rfl⟩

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

/-- Inputs to a `Backend.runFn` call. This is data. -/
public structure RunFnInput (R : Type) where
  /-- the target register convention -/
  conv : Backend.RegConv R
  /-- the input virtual-register function -/
  fn : Lin.Fn Nat
  /-- the resulting register-allocated function -/
  allocated : Lin.Fn (Lin.Loc R)
  /-- the target word width in bits -/
  wordBits : Nat

/-- `Backend.runFn` preserves the function's name, data-block size, hidden-result flag, and
hidden-call list. -/
private theorem runFn_header {R : Type} [DecidableEq R] [Repr R] [Inhabited R] (r : RunFnInput R)
    (ok : Backend.runFn r.conv r.wordBits r.fn = .ok r.allocated) :
    r.allocated.name = r.fn.name ∧
      r.allocated.dataBytes = r.fn.dataBytes ∧
      r.allocated.hiddenResult = r.fn.hiddenResult ∧
      r.allocated.hiddenCalls = r.fn.hiddenCalls := by
  simp only [Backend.runFn, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i allocatedOk
  split at ok
  · cases ok
  have hAlloc := Except.ok.inj ok
  simp only [Backend.checkAlloc, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at allocatedOk
  split at allocatedOk
  · cases allocatedOk
  split at allocatedOk
  · cases allocatedOk
  split at allocatedOk
  · cases allocatedOk
  have hCheck := Except.ok.inj allocatedOk
  have h := Backend.Opt.optimise_header (Backend.passes r.conv r.wordBits) (Backend.branchFn r.fn)
  rw [← hAlloc, ← hCheck]
  exact
    ⟨congrArg Lin.Fn.name h, congrArg Lin.Fn.dataBytes h, congrArg Lin.Fn.hiddenResult h,
      congrArg Lin.Fn.hiddenCalls h⟩

/-- The backend keeps a function's name and the size of its data block. -/
public theorem runFn_keeps {R : Type} [DecidableEq R] [Repr R] [Inhabited R] (input : RunFnInput R)
    (ok : Backend.runFn input.conv input.wordBits input.fn = .ok input.allocated) :
    input.allocated.name = input.fn.name ∧ input.allocated.dataBytes = input.fn.dataBytes :=
  ⟨(runFn_header input ok).1, (runFn_header input ok).2.1⟩

/-- The backend keeps whether a result goes through a hidden pointer and the hidden calls. -/
public theorem runFn_hidden {R : Type} [DecidableEq R] [Repr R] [Inhabited R] (input : RunFnInput R)
    (ok : Backend.runFn input.conv input.wordBits input.fn = .ok input.allocated) :
    input.allocated.hiddenResult = input.fn.hiddenResult ∧
      input.allocated.hiddenCalls = input.fn.hiddenCalls :=
  (runFn_header input ok).2.2

/-! ## The chain -/

/-- The stack a call from `sp` may use, the `need` bytes below its return address, which is
the free stack of `Lower.Realises` for the call. -/
@[expose]
public def callStack (L : LinkTarget) (sp : BitVec L.wordBits) (need : Nat) : Nat → Bool :=
  Backend.inRange (sp.toNat + L.retBytes - need) need

/-- The Flat context in which the compiled functions run on the machine `env`, with the calls
meaning `calls`. -/
@[expose]
public def flatCtx (L : LinkTarget) (env : L.Env) (calls : CallEnv L.wordBits) :
    Flat.Ctx L.wordBits :=
  { env := calls, oracle := L.oracle env, syscalls := L.syscalls env }

/-- Where a compiled Core function's code sits on target `L`: the machine environment, the loaded
code pieces, the function's entry address, its stack budget, its Core signature, and proof that
`L.width.bits = L.wordBits`. This is a mix: the first five fields are data, and `hbits` is
proof-only evidence. -/
public structure CoreSite (L : LinkTarget) where
  /-- the target machine environment -/
  env : L.Env
  /-- the loaded code pieces -/
  code : List Backend.CodePiece
  /-- the address of the function's first instruction -/
  addr : Nat
  /-- the stack bytes a call may use, its return address included -/
  need : Nat
  /-- the function's Core signature -/
  sig : Core.Sig
  /-- proof that the target width matches the machine word size -/
  hbits : L.width.bits = L.wordBits

/-- The code at `site.addr` realises the Core meaning `core` of a function with signature
`site.sig`, using `site.need` bytes of stack and, when `cost` at the call's Core arguments is a
number, at most that many instructions: from every entry under the C convention with the code
pieces `site.code` in place and no byte undefined, whose memory, as Lin views it with the call's
stack hidden, represents the Core arguments, and for which the Core call gives back a result, the
machine returns with an outcome that represents the result, or ends the process on the way, and its
stack pointer stays within the call's stack. This is a `Prop`. -/
@[expose]
public def RealisesCoreAt {L : LinkTarget} (site : CoreSite L) (cost : List Core.Val → Option Nat)
    (core : Core.FnMeaning) : Prop :=
  ∀ (entry : L.State) (sp retAddr : BitVec L.wordBits) (args : List (BitVec L.wordBits))
    (linMem : Memory) (hidden : Nat → Bool) (conv : Convention) (vals : List Core.Val)
    (result : Core.CallResult),
    L.CodeIn site.env (L.mem entry) site.code →
      L.EntryOk site.addr (Lower.Convention.hiddenOf L.width site.sig) args retAddr site.need entry
        sp →
      Backend.MemView linMem (L.mem entry) (fun a => hidden a || callStack L sp site.need a) →
      (∀ addr, L.undef entry addr = false) →
      Convention.ofSig L.width site.sig = .ok conv →
      (callView L.width site.sig conv vals (args.map BitVec.toNat) linMem).represents = true →
      core vals (L.world entry) = some result →
      ∃ (outcome : CallOutcome L.wordBits) (steps : Nat) (final : L.State),
        Lower.Represents L.width (callStack L sp site.need) site.sig conv (args.map BitVec.toNat)
            linMem (callView L.width site.sig conv vals (args.map BitVec.toNat) linMem).spans result
            (site.hbits ▸ outcome) ∧
          L.stepN site.env steps entry = some final ∧
          (L.ExitOk entry sp retAddr site.need hidden outcome final ∨ L.ExitedEarly outcome final) ∧
          L.SpWithin site.env entry steps (sp.toNat + L.retBytes - site.need)
            (sp.toNat + L.retBytes) ∧
          ∀ bound, cost vals = some bound → steps ≤ bound

/-- The code at `site.addr` realises the Core meaning `core` as `RealisesCoreAt` says, within a
cost that is the same for every call. -/
public abbrev RealisesCore {L : LinkTarget} (site : CoreSite L) (cost : Option Nat)
    (core : Core.FnMeaning) : Prop :=
  RealisesCoreAt site (fun _ => cost) core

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

/-- A call frame with enough stack budget below the current stack pointer: the frame's own stack
bytes fit in `need` and `need` bytes fit below `sp`. This is a mix: the first three fields are
data, while `fits` and `room` are proof-only evidence. -/
public structure FrameInStack (L : LinkTarget) where
  /-- the callee's stack frame -/
  frame : Backend.Frame L.Reg
  /-- the stack pointer at entry -/
  sp : BitVec L.wordBits
  /-- the stack budget for the call in bytes -/
  need : Nat
  /-- the frame's stack bytes fit within `need` -/
  fits : frame.stackBytes ≤ need
  /-- `need` bytes fit below `sp` -/
  room : need ≤ sp.toNat

/-- The data block of a call lies in the call's stack. -/
public theorem dataBlock_in_callStack {L : LinkTarget} (inStack : FrameInStack L) {addr : Nat}
    (above : L.dataAddrAt inStack.frame inStack.sp ≤ addr)
    (below : addr < L.dataAddrAt inStack.frame inStack.sp + inStack.frame.dataBytes) :
    callStack L inStack.sp inStack.need addr = true := by
  have inside := Frame.data_le_stackBytes inStack.frame
  have fits := inStack.fits
  have room := inStack.room
  simp only [Backend.SelTarget.dataAddrAt] at above below
  simp only [callStack, Backend.inRange, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The data block of a call ends below `2 ^ 64`, under the saved registers and the return
address of its frame. -/
public theorem dataBlock_below {L : LinkTarget} (inStack : FrameInStack L)
    (noWrap : inStack.sp.toNat + L.retBytes < 2 ^ L.wordBits) :
    L.dataAddrAt inStack.frame inStack.sp + inStack.frame.dataBytes ≤ 2 ^ L.wordBits := by
  have := inStack.frame.data_below_saved
  have fits := inStack.fits
  have room := inStack.room
  simp only [Backend.SelTarget.dataAddrAt, Backend.Frame.stackBytes, Backend.Frame.rbpOffset] at *
  omega

/-- Machine words read back as numbers and made words again are the words. -/
public theorem map_ofNat_toNat {wordBits : Nat} :
    ∀ args : List (BitVec wordBits), (args.map BitVec.toNat).map (BitVec.ofNat wordBits) = args
  | [] => rfl
  | _ :: tail => by simp [map_ofNat_toNat tail]

/-- `castOutcome h o` transports `o` across the width equality `h`. -/
@[expose]
public def castOutcome {a b : Nat} (h : a = b) (o : CallOutcome a) : CallOutcome b :=
  h ▸ o

/-- `castCallEnv h calls` transports `calls` across the width equality `h`. -/
private def castCallEnv {a b : Nat} (h : a = b) (calls : CallEnv b) : CallEnv a :=
  h ▸ calls

/-- Transporting a `CallOutcome` across a width equality keeps its `world`. -/
public theorem cast_outcome_world {a b : Nat} (h : a = b) (o : CallOutcome a) :
    (h ▸ o).world = o.world := by
  cases h
  rfl

/-- Transporting a `CallOutcome` across a width equality keeps its `mem`. -/
public theorem cast_outcome_mem {a b : Nat} (h : a = b) (o : CallOutcome a) :
    (h ▸ o).mem = o.mem := by
  cases h
  rfl

/-- Transporting a value back and forth across an equality is the identity. -/
public theorem cast_symm_cast {α : Nat → Type} {a b : Nat} (h : a = b) (x : α b) :
    (h ▸ (h.symm ▸ x) : α b) = x := by
  cases h
  rfl

/-- Transporting a value forth and back across an equality is the identity. -/
public theorem cast_cast_symm {α : Nat → Type} {a b : Nat} (h : a = b) (x : α a) :
    (h.symm ▸ (h ▸ x) : α a) = x := by
  cases h
  rfl

/-- Transporting a list of bitvectors across a width equality keeps their `toNat` values. -/
public theorem cast_map_toNat {a b : Nat} (h : a = b) (xs : List (BitVec b)) :
    (h.symm ▸ xs).map BitVec.toNat = xs.map BitVec.toNat := by
  cases h
  rfl

/-- Equal transported `CallOutcome.results` give equal `results`. -/
public theorem cast_outcome_results_inj {a b : Nat} (h : a = b) {o₁ o₂ : CallOutcome b}
    (eq : (h.symm ▸ o₁).results = (h.symm ▸ o₂).results) : o₁.results = o₂.results := by
  cases h
  exact eq

/-- Numbers read from machine words are below `2 ^ wordBits`. -/
public theorem map_toNat_lt {wordBits : Nat} (args : List (BitVec wordBits)) :
    ∀ word ∈ args.map BitVec.toNat, word < 2 ^ wordBits := by
  intro word member
  obtain ⟨arg, -, rfl⟩ := List.mem_map.mp member
  exact arg.isLt

/-- Inputs for transporting a Flat run across a word-width equality. This is data. -/
private structure FlatCastRun (L : LinkTarget) (w : Nat) where
  /-- the target machine environment -/
  env : L.Env
  /-- the call environment at `L.wordBits` -/
  calls : CallEnv L.wordBits
  /-- the Flat function being run -/
  flatFn : Flat.Fn
  /-- the Flat interpreter fuel -/
  fuel : Nat
  /-- the data-block base address -/
  dataAddr : Nat
  /-- the Flat cost charged by the run -/
  flatCost : Nat
  /-- the world at function entry -/
  world : World
  /-- the argument words at `L.wordBits` -/
  args : List (BitVec L.wordBits)
  /-- the Flat memory at function entry -/
  flatMem : Memory
  /-- the returned outcome at width `w` -/
  out : CallOutcome w

/-- A Flat run at width `w` transports across `w = L.wordBits` to a run in `flatCtx`. -/
private theorem flatRun_cast_width {L : LinkTarget} {w : Nat} (h : w = L.wordBits)
    (r : FlatCastRun L w)
    (hrun :
      r.flatFn.run
          { env := castCallEnv h r.calls, oracle := L.oracle r.env, syscalls := L.syscalls r.env }
          r.fuel r.dataAddr r.world ((r.args.map BitVec.toNat).map (BitVec.ofNat w)) r.flatMem =
        .returned ⟨r.out, r.flatCost⟩) :
    r.flatFn.run (flatCtx L r.env r.calls) r.fuel r.dataAddr r.world r.args r.flatMem =
      .returned ⟨castOutcome h r.out, r.flatCost⟩ := by
  subst h
  simpa [flatCtx, castCallEnv, castOutcome, map_ofNat_toNat r.args] using hrun

/-- A machine run matching a Flat call outcome within an optional cost bound. This is proof-only
evidence. -/
public structure FlatMachineRun (L : LinkTarget) (env : L.Env) (entry : L.State)
    (sp retAddr : BitVec L.wordBits) (need : Nat) (hidden : Nat → Bool)
    (out : CallOutcome L.wordBits) (bound : Option Nat) (steps : Nat) (final : L.State) : Prop where
  /-- the machine steps from `entry` to `final` in `steps` steps -/
  stepped : L.stepN env steps entry = some final
  /-- the run either exits cleanly or exits early with `out` -/
  exit : L.ExitOk entry sp retAddr need hidden out final ∨ L.ExitedEarly out final
  /-- the stack pointer stays within the call's stack region -/
  within : L.SpWithin env entry steps (sp.toNat + L.retBytes - need) (sp.toNat + L.retBytes)
  /-- when a bound is present, `steps` stays within it -/
  stepsLe : ∀ b, bound = some b → steps ≤ b

/-- The caller's memory `linMem` and the Flat memory with the machine's data block attached agree
outside the call stack and on all readable addresses, and no region covers the call stack. This is
proof-only evidence. -/
private structure FlatMemFacts (L : LinkTarget) (sp : BitVec L.wordBits) (need : Nat)
    (linMem flatMem : Memory) : Prop where
  /-- bytes outside the call stack agree -/
  outside : ∀ addr, callStack L sp need addr = false → flatMem.bytes addr = linMem.bytes addr
  /-- accessible regions and bytes agree -/
  agree : AgreeAccessible linMem flatMem
  /-- no region covers an address inside the call stack -/
  noRegion :
    ∀ addr,
      callStack L sp need addr = true →
        (flatMem.regions.any fun region => region.contains addr) = false

/-- Inputs for comparing the caller's memory with the Flat memory holding the machine's data block.
This is data. -/
private structure FlatMemInput (L : LinkTarget) where
  /-- the register-allocated function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- the code placement -/
  placement : Backend.Placement
  /-- the entry machine state -/
  entry : L.State
  /-- the entry stack pointer -/
  sp : BitVec L.wordBits
  /-- the caller's memory view -/
  linMem : Memory
  /-- the hidden address predicate -/
  hidden : Nat → Bool

/-- A `MemView` hiding the call stack yields `FlatMemFacts` for the Flat memory with the frame's
data block attached. -/
private theorem flatMemFacts_of_view {L : LinkTarget} (i : FlatMemInput L)
    (room : L.stackNeed i.placement i.allocated ≤ i.sp.toNat)
    (view :
      Backend.MemView i.linMem (L.mem i.entry)
        (fun a => i.hidden a || callStack L i.sp (L.stackNeed i.placement i.allocated) a)) :
    FlatMemFacts L i.sp (L.stackNeed i.placement i.allocated) i.linMem
      (Backend.withMachineBlock i.linMem (L.mem i.entry) (L.dataAddrAt (L.frameOf i.allocated) i.sp)
        (L.frameOf i.allocated).dataBytes) := by
  let need : Nat := L.stackNeed i.placement i.allocated
  let frame : Backend.Frame L.Reg := L.frameOf i.allocated
  let dataAddr : Nat := L.dataAddrAt frame i.sp
  have inBlock :
    ∀ addr,
      dataAddr ≤ addr → addr < dataAddr + frame.dataBytes → callStack L i.sp need addr = true :=
    fun _ =>
    dataBlock_in_callStack
      ⟨frame, i.sp, need, stackBytes_le_stackNeed L i.placement i.allocated, room⟩
  have outside :
    ∀ addr,
      callStack L i.sp need addr = false →
        (Backend.withMachineBlock i.linMem (L.mem i.entry) dataAddr frame.dataBytes).bytes addr =
          i.linMem.bytes addr := by
    intro addr notFree
    have notBlock : ¬(dataAddr ≤ addr ∧ addr < dataAddr + frame.dataBytes) := fun ⟨above, below⟩ =>
      by simp [inBlock addr above below] at notFree
    simp only [Backend.withMachineBlock, ite_eq_right notBlock]
  have notStack : ∀ addr, i.linMem.readable addr 1 = true → callStack L i.sp need addr = false := by
    intro addr readable
    have hiddenNot := (view.readable addr readable).2
    simp only [Bool.or_eq_false_iff] at hiddenNot
    exact hiddenNot.2
  refine
    ⟨outside, ⟨rfl, fun addr readable => outside addr (notStack addr readable)⟩, fun addr free =>
      ?_⟩
  cases covered :
    (Backend.withMachineBlock i.linMem (L.mem i.entry) dataAddr frame.dataBytes).regions.any
      fun region => region.contains addr
  · rfl
  · have readable : i.linMem.readable addr 1 = true := by
      rw [Memory.readable_one]
      exact covered
    have hnot := notStack addr readable
    rw [hnot] at free
    cases free

/-- Context for lifting a Flat machine simulation to `RealisesCoreAt` for a narrowed Core meaning
`smaller` obeying a world-interval guard `guard`. This is data. -/
public structure CoreFlatGuardedCtx (L : LinkTarget) where
  /-- the Core function context -/
  core : Core.Ctx
  /-- the source Core function -/
  f : Core.Fn
  /-- the lowered Flat function -/
  flatFn : Flat.Fn
  /-- the register-allocated function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- the target machine environment -/
  env : L.Env
  /-- the code placement -/
  placement : Backend.Placement
  /-- the call environment -/
  calls : CallEnv L.wordBits
  /-- the per-argument step cost bound -/
  cost : List Core.Val → Option Nat
  /-- the narrowed Core meaning being realised -/
  smaller : Core.FnMeaning
  /-- world-interval guard obeyed by `smaller` -/
  guard : World → World → Prop

/-- Proof-only premises for `core_realises_of_flat_guarded`. -/
public structure CoreFlatGuardedPremises {L : LinkTarget} (hbits : L.width.bits = L.wordBits)
    (ctx : CoreFlatGuardedCtx L) : Prop where
  /-- `ctx.f` compiles and satisfies `Lower.Premises` -/
  compiled :
    CoreCompiled hbits ctx.core ctx.f ctx.flatFn ctx.allocated ctx.env ctx.placement ctx.calls
  /-- `ctx.smaller` is contained in `ctx.f.meaning ctx.core` on reference-free arguments -/
  sub :
    ∀ vals world r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        ctx.smaller vals world = some r → ctx.f.meaning ctx.core vals world = some r
  /-- every outcome of `ctx.smaller` satisfies `ctx.guard` -/
  guardHolds : ∀ vals world r, ctx.smaller vals world = some r → ctx.guard world r.world

/-- Guarded version of `core_realises_of_flat`: lifts a Flat machine simulation to `RealisesCoreAt`
for `ctx.smaller`, passing `ctx.guard (L.world entry) out.world` to `machine`. -/
public theorem core_realises_of_flat_guarded {L : LinkTarget} {hbits : L.width.bits = L.wordBits}
    (lower : Lower.Statement) (ctx : CoreFlatGuardedCtx L)
    (premises : CoreFlatGuardedPremises hbits ctx)
    (machine :
      ∀ (vals : List Core.Val) (entry : L.State) (sp retAddr : BitVec L.wordBits)
        (args : List (BitVec L.wordBits)) (linMem : Memory) (hidden : Nat → Bool)
        (out : CallOutcome L.wordBits) (fuel flatCost : Nat),
        L.CodeIn ctx.env (L.mem entry) ctx.placement.code →
          L.EntryOk ctx.placement.codeBase ctx.allocated.hiddenResult args retAddr
            (L.stackNeed ctx.placement ctx.allocated) entry sp →
          Backend.MemView linMem (L.mem entry)
            (fun a =>
              hidden a ||
                Backend.inRange (sp.toNat + L.retBytes - L.stackNeed ctx.placement ctx.allocated)
                  (L.stackNeed ctx.placement ctx.allocated) a) →
          (∀ addr, L.undef entry addr = false) →
          ctx.guard (L.world entry) out.world →
          ctx.flatFn.run (flatCtx L ctx.env ctx.calls) fuel
              (L.dataAddrAt (L.frameOf ctx.allocated) sp) (L.world entry) args
              (Backend.withMachineBlock linMem (L.mem entry)
                (L.dataAddrAt (L.frameOf ctx.allocated) sp) (L.frameOf ctx.allocated).dataBytes) =
            .returned ⟨out, flatCost⟩ →
          flatCost ≤ Lower.tickBoundAt L.width ctx.f ctx.flatFn vals →
          ∃ (steps : Nat) (final : L.State),
            FlatMachineRun L ctx.env entry sp retAddr (L.stackNeed ctx.placement ctx.allocated)
              hidden out (ctx.cost vals) steps final) :
    RealisesCoreAt
      { env := ctx.env, code := ctx.placement.code, addr := ctx.placement.codeBase,
        need := L.stackNeed ctx.placement ctx.allocated, sig := ctx.f.sig, hbits := hbits }
      ctx.cost ctx.smaller := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents coreReturns
  let need : Nat := L.stackNeed ctx.placement ctx.allocated
  let frame : Backend.Frame L.Reg := L.frameOf ctx.allocated
  let dataAddr : Nat := L.dataAddrAt frame sp
  let flatMem : Memory := Backend.withMachineBlock linMem (L.mem entry) dataAddr frame.dataBytes
  have memFacts :=
    flatMemFacts_of_view ⟨ctx.allocated, ctx.placement, entry, sp, linMem, hidden⟩
      entryOk.stackRoom.1 view
  have sameView := memFacts.agree.callView ⟨L.width, ctx.f.sig, conv, vals, args.map BitVec.toNat⟩
  have lowerPrem := premises.compiled.premises sp entryOk.aligned entryOk.stackRoom.1 entryOk.noWrap
  have fullReturns :=
    premises.sub vals (L.world entry) result
      (Lower.callView_refFree ⟨L.width, ctx.f.sig, conv, vals, args.map BitVec.toNat, linMem⟩
        represents)
      coreReturns
  have lowerOut :=
    lower L.width ctx.core
      { env := castCallEnv hbits ctx.calls, oracle := L.oracle ctx.env,
        syscalls := L.syscalls ctx.env }
      ctx.f ctx.flatFn dataAddr (callStack L sp need) premises.compiled.lowered lowerPrem conv
      convOk vals (L.world entry) result (args.map BitVec.toNat) flatMem
      (by
        rw [hbits]
        exact map_toNat_lt args)
      (by
        rw [sameView]
        exact represents)
      memFacts.noRegion fullReturns
  obtain ⟨out, runInfo, outRepresents⟩ := lowerOut
  obtain ⟨fuel, flatCost, runFacts⟩ := runInfo
  have ran' :=
    flatRun_cast_width hbits
      ⟨ctx.env, ctx.calls, ctx.flatFn, fuel, dataAddr, flatCost, L.world entry, args, flatMem, out⟩
      runFacts.1
  have guardOut : ctx.guard (L.world entry) (castOutcome hbits out).world := by
    rw [castOutcome, cast_outcome_world, outRepresents.world]
    exact premises.guardHolds vals (L.world entry) result coreReturns
  have entryOk' :
    L.EntryOk ctx.placement.codeBase ctx.allocated.hiddenResult args retAddr need entry sp := by
    obtain ⟨servicedFn, hServ, hRun⟩ := premises.compiled.compiled.backend_split
    let runInput : RunFnInput L.Reg := ⟨L.kit.conv, servicedFn, ctx.allocated, L.wordBits⟩
    rw [(runFn_hidden runInput hRun).1, serviceLowerFn_hiddenResult hServ]
    change L.EntryOk ctx.placement.codeBase ctx.flatFn.hiddenResult args retAddr need entry sp
    rw [(lowerFn_hidden premises.compiled.lowered).1]
    exact entryOk
  obtain ⟨steps, final, machRun⟩ :=
    machine vals entry sp retAddr args linMem hidden (castOutcome hbits out) fuel flatCost codeIn
      entryOk' view defined guardOut ran' runFacts.2
  rw [sameView] at outRepresents
  refine
    ⟨castOutcome hbits out, steps, final, ?_, machRun.stepped, machRun.exit, machRun.within,
      machRun.stepsLe⟩
  let call : RepresentsCall :=
    ⟨L.width, ctx.f.sig, conv, args.map BitVec.toNat,
      (callView L.width ctx.f.sig conv vals (args.map BitVec.toNat) linMem).spans, result, out⟩
  have hrep :=
    Represents.of_agree (mem := linMem) (mem' := flatMem) ⟨rfl, memFacts.outside⟩ call outRepresents
  simpa only [castOutcome, cast_cast_symm hbits out] using hrep

/-- Context for lifting a Flat machine simulation to `RealisesCoreAt`. This is data. -/
public structure CoreFlatCtx (L : LinkTarget) where
  /-- the Core function context -/
  core : Core.Ctx
  /-- the source Core function -/
  f : Core.Fn
  /-- the lowered Flat function -/
  flatFn : Flat.Fn
  /-- the register-allocated function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- the target machine environment -/
  env : L.Env
  /-- the code placement -/
  placement : Backend.Placement
  /-- the call environment -/
  calls : CallEnv L.wordBits
  /-- the per-argument step cost bound -/
  cost : List Core.Val → Option Nat

/-- The machine code of a compiled Core function realises the function's Core meaning within a cost
at each call's arguments, when the machine runs the code as the Flat function runs, within that
cost, from every Flat run that charges at most `Lower.tickBoundAt` at those arguments.
`Lower.Statement`, applied to the caller's memory with the data block's bytes taken from the
machine, gives a Flat run that represents the Core result, and `machine` gives a machine run that
ends as that Flat run does. The two memories differ only in the data block, which lies in the
call's stack, where the caller's memory has no region. -/
public theorem core_realises_of_flat {L : LinkTarget} {hbits : L.width.bits = L.wordBits}
    (lower : Lower.Statement) (ctx : CoreFlatCtx L)
    (compiled :
      CoreCompiled hbits ctx.core ctx.f ctx.flatFn ctx.allocated ctx.env ctx.placement ctx.calls)
    (machine :
      ∀ (vals : List Core.Val) (entry : L.State) (sp retAddr : BitVec L.wordBits)
        (args : List (BitVec L.wordBits)) (linMem : Memory) (hidden : Nat → Bool)
        (out : CallOutcome L.wordBits) (fuel flatCost : Nat),
        L.CodeIn ctx.env (L.mem entry) ctx.placement.code →
          L.EntryOk ctx.placement.codeBase ctx.allocated.hiddenResult args retAddr
            (L.stackNeed ctx.placement ctx.allocated) entry sp →
          Backend.MemView linMem (L.mem entry)
            (fun a =>
              hidden a ||
                Backend.inRange (sp.toNat + L.retBytes - L.stackNeed ctx.placement ctx.allocated)
                  (L.stackNeed ctx.placement ctx.allocated) a) →
          (∀ addr, L.undef entry addr = false) →
          ctx.flatFn.run (flatCtx L ctx.env ctx.calls) fuel
              (L.dataAddrAt (L.frameOf ctx.allocated) sp) (L.world entry) args
              (Backend.withMachineBlock linMem (L.mem entry)
                (L.dataAddrAt (L.frameOf ctx.allocated) sp) (L.frameOf ctx.allocated).dataBytes) =
            .returned ⟨out, flatCost⟩ →
          flatCost ≤ Lower.tickBoundAt L.width ctx.f ctx.flatFn vals →
          ∃ (steps : Nat) (final : L.State),
            FlatMachineRun L ctx.env entry sp retAddr (L.stackNeed ctx.placement ctx.allocated)
              hidden out (ctx.cost vals) steps final) :
    RealisesCoreAt
      { env := ctx.env, code := ctx.placement.code, addr := ctx.placement.codeBase,
        need := L.stackNeed ctx.placement ctx.allocated, sig := ctx.f.sig, hbits := hbits }
      ctx.cost (ctx.f.meaning ctx.core) :=
  core_realises_of_flat_guarded lower
    ⟨ctx.core, ctx.f, ctx.flatFn, ctx.allocated, ctx.env, ctx.placement, ctx.calls, ctx.cost,
      ctx.f.meaning ctx.core, fun _ _ => True⟩
    ⟨compiled, fun _s _v _w _r h => h, fun _s _v _w _r => trivial⟩
    fun vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined _ ran
      costLe =>
    machine vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined
      ran costLe

/-- Inputs and compilation premises for `core_realises_guarded`. This is a mix of data and
proof-only evidence. -/
public structure CoreCompileGuardedSite (L : LinkTarget) (proved : L.Facts) where
  /-- Core evaluation context -/
  core : Core.Ctx
  /-- Core function being compiled -/
  fn : Core.Fn
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- target machine environment -/
  env : L.Env
  /-- linked placement of code and symbols -/
  placement : Backend.Placement
  /-- call environment for callee meanings -/
  calls : CallEnv L.wordBits
  /-- narrowed Core meaning being realised -/
  smaller : Core.FnMeaning
  /-- world-interval guard obeyed by `smaller` -/
  guard : World → World → Prop
  /-- the function passes lowering, backend passes, and emission -/
  compiled :
    CoreCompiled (L.width_bits proved.wordBits_eq) core fn flatFn allocated env placement calls
  /-- `smaller` is contained in `fn.meaning core` on reference-free inputs -/
  sub :
    ∀ vals world r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        smaller vals world = some r → fn.meaning core vals world = some r
  /-- every outcome of `smaller` obeys `guard` -/
  guardHolds : ∀ vals world r, smaller vals world = some r → guard world r.world
  /-- every call in `calls` appends to `world` -/
  callsAppend : ∀ sym w a m o, calls sym w a m = some o → w <+: o.world
  /-- `L.syscalls env` is `SyscallSpec.linux` -/
  syscalls : L.syscalls env = SyscallSpec.linux
  /-- `guard` is inherited by sub-intervals -/
  guardSub : ∀ {a b c d}, a <+: b → c <+: d → guard a d → guard b c
  /-- `calls` implements `L.os.serviceCalls` against `env`'s syscalls and oracle under `guard` -/
  impl : ImplementsServicesGuarded L guard (L.syscalls env) (L.oracle env) calls
  /-- every called symbol in `allocated.code` realises its meaning -/
  callees :
    L.CalleesRealise env placement calls (Backend.callSyms allocated.code) allocated.hiddenCalls

/-- Guarded version of `core_realises`: proves `RealisesCore` for `site.smaller` under
`site.guard`. -/
public theorem core_realises_guarded {L : LinkTarget} (proved : L.Facts) (lower : Lower.Statement)
    (site : CoreCompileGuardedSite L proved) :
    RealisesCore
      { env := site.env, code := site.placement.code, addr := site.placement.codeBase,
        need := L.stackNeed site.placement site.allocated, sig := site.fn.sig,
        hbits := L.width_bits proved.wordBits_eq }
      none site.smaller :=
  core_realises_of_flat_guarded lower
    ⟨site.core, site.fn, site.flatFn, site.allocated, site.env, site.placement, site.calls, fun _ =>
      none, site.smaller, site.guard⟩
    ⟨site.compiled, site.sub, site.guardHolds⟩
    fun _ entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined hg ran
      _ =>
    by
    obtain ⟨em⟩ := emittedCode_of site.compiled.compiled
    have hruns :=
      flat_allocated_runs_guarded proved
        ⟨site.env, site.calls, site.guard, site.flatFn, site.allocated, sp, L.mem entry, linMem,
          L.world entry, args, fuel, ⟨out, flatCost⟩, site.callsAppend, site.syscalls,
          site.guardSub, site.impl, hg⟩
        site.compiled.compiled.backend ran
    obtain ⟨steps, final, hsel⟩ :=
      proved.select site.allocated em.instrs em.asm site.env site.placement em.bytes site.calls
        em.selected em.assembled em.aligned em.patched em.placed site.callees entry sp retAddr args
        linMem hidden out codeIn entryOk view defined ⟨fun _ _ => 0, ⟨out, flatCost⟩, hruns, rfl⟩
    exact ⟨steps, final, ⟨hsel.1, hsel.2.1, hsel.2.2, fun _ none => by cases none⟩⟩

/-- Inputs and compilation premises for `core_realises`. This is a mix of data and proof-only
evidence. -/
public structure CoreCompileSite (L : LinkTarget) (proved : L.Facts) where
  /-- Core evaluation context -/
  core : Core.Ctx
  /-- Core function being compiled -/
  fn : Core.Fn
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- target machine environment -/
  env : L.Env
  /-- linked placement of code and symbols -/
  placement : Backend.Placement
  /-- call environment for callee meanings -/
  calls : CallEnv L.wordBits
  /-- the function passes lowering, backend passes, and emission -/
  compiled :
    CoreCompiled (L.width_bits proved.wordBits_eq) core fn flatFn allocated env placement calls
  /-- `calls` implements `L.os.serviceCalls` against `env`'s syscalls and oracle -/
  impl : ImplementsServices L (L.syscalls env) (L.oracle env) calls
  /-- every called symbol in `allocated.code` realises its meaning -/
  callees :
    L.CalleesRealise env placement calls (Backend.callSyms allocated.code) allocated.hiddenCalls

/-- The machine code of a compiled Core function realises the function's Core meaning, when the
symbols it calls realise theirs. It is `core_realises_of_flat` with the machine run `flat_realises`
gives. -/
public theorem core_realises {L : LinkTarget} (proved : L.Facts) (lower : Lower.Statement)
    (site : CoreCompileSite L proved) :
    RealisesCore
      { env := site.env, code := site.placement.code, addr := site.placement.codeBase,
        need := L.stackNeed site.placement site.allocated, sig := site.fn.sig,
        hbits := L.width_bits proved.wordBits_eq }
      none (site.fn.meaning site.core) :=
  core_realises_of_flat lower
    ⟨site.core, site.fn, site.flatFn, site.allocated, site.env, site.placement, site.calls, fun _ =>
      none⟩
    site.compiled
    fun _ entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined ran _ =>
    by
    obtain ⟨steps, final, hFlat⟩ :=
      flat_realises
        ⟨L, site.flatFn, site.allocated, site.env, site.placement, site.calls, site.impl⟩ proved
        site.compiled.compiled site.callees entry sp retAddr args linMem hidden out codeIn entryOk
        view defined ⟨fuel, ⟨out, flatCost⟩, ran, rfl⟩
    exact ⟨steps, final, ⟨hFlat.1, hFlat.2.1, hFlat.2.2, fun _ none => by cases none⟩⟩

end Millipede.Link
