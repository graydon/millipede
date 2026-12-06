module

public import Millipede.Link.Compose
public import Millipede.Compile.LowerCorrect

/-!
# From Core to the machine for one function

`core_realises` proves that the machine code of a compiled Core function realises the function's
Core meaning, in the sense of `RealisesCore`: from every entry under the C convention whose
memory represents the Core arguments, the machine returns, or ends the process on the way, with
an outcome that represents the Core result. It joins `Lower.Statement` with `flat_realises`, so
it rests on `Lower.Statement`, and it assumes, as `Lower.Statement` and `X64.select_correct` do,
that the function's callees realise their meanings.

The two statements meet at the memory a call sees. Lower's view is the caller's memory, in which
no region covers the stack below the caller, and Flat runs on that memory with the bytes of the
callee's data block taken from the machine, which `Backend.withMachineBlock` gives. The block lies in
the callee's stack, which the caller's memory does not cover, so the two memories agree at every
address the caller's memory covers. `callView_congr` and `Represents.of_agree` show that what
Lower reads and promises depends only on those addresses.
-/

@[expose] public section

namespace Millipede.Link

open Millipede.Lower

/-! ## Memory that agrees where it is accessible -/

/-- An address a region of a memory covers, which is an address one byte of may be read. -/
theorem Memory.readable_one {mem : Memory} {addr : Nat} :
    mem.readable addr 1 = (mem.regions.any fun region => region.contains addr) := by
  simp [Memory.readable]

/-- Each byte of a readable run is readable. -/
theorem Memory.readable_of_readable {mem : Memory} {addr count i : Nat}
    (readable : mem.readable addr count = true) (lt : i < count) :
    mem.readable (addr + i) 1 = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at readable
  simpa [Memory.readable] using readable i lt

/-- A writable run is readable. -/
theorem Memory.readable_of_writable {mem : Memory} {addr count : Nat}
    (writable : mem.writable addr count = true) : mem.readable addr count = true := by
  simp only [Memory.writable, Memory.readable, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true] at writable ⊢
  intro i lt
  obtain ⟨region, member, -, contains⟩ := writable i lt
  exact ⟨region, member, contains⟩

/-- Two memories agree where the first is accessible: they have the same regions, and the same
byte at every address a region covers. This is proof-only evidence. -/
structure AgreeAccessible (mem mem' : Memory) : Prop where
  /-- the same regions -/
  regions : mem'.regions = mem.regions
  /-- the same byte at every readable address -/
  bytes : ∀ addr, mem.readable addr 1 = true → mem'.bytes addr = mem.bytes addr

theorem AgreeAccessible.readable {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (addr count : Nat) : mem'.readable addr count = mem.readable addr count := by
  simp [Memory.readable, agree.regions]

theorem AgreeAccessible.writable {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (addr count : Nat) : mem'.writable addr count = mem.writable addr count := by
  simp [Memory.writable, agree.regions]

/-- Reading accessible bytes gives the same bytes from either memory. -/
theorem AgreeAccessible.readBytes {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    {addr count : Nat} (readable : mem.readable addr count = true) :
    mem'.readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes, List.map_inj_left, List.mem_range]
  intro i lt
  exact agree.bytes _ (Memory.readable_of_readable readable lt)

/-- Whether memory holds bytes as a span says is the same in two memories that agree where the
first is accessible: when the span's access fails both say no, and otherwise its bytes agree. -/
theorem AgreeAccessible.holdsBytes {mem mem' : Memory} (agree : AgreeAccessible mem mem')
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
    · simp [agree.writable, writable,
        agree.readBytes (Memory.readable_of_writable writable)]

theorem AgreeAccessible.paramView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (width : Core.Width) (cls : ParamClass) (ty : Core.Ty) (v : Core.Val) (words : List Nat) :
    Lower.paramView width mem' cls ty v words = Lower.paramView width mem cls ty v words := by
  unfold Lower.paramView
  split <;> simp only [agree.holdsBytes]

theorem AgreeAccessible.argsView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (width : Core.Width) : ∀ (classes : List ParamClass) (tys : List Core.Ty)
      (vals : List Core.Val) (words : List Nat),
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
theorem AgreeAccessible.callView {mem mem' : Memory} (agree : AgreeAccessible mem mem')
    (width : Core.Width) (sig : Core.Sig) (conv : Convention) (vals : List Core.Val)
    (words : List Nat) :
    Lower.callView width sig conv vals words mem' = Lower.callView width sig conv vals words mem := by
  simp only [Lower.callView, agree.argsView, agree.writable]

/-- What a call promises about its outcome against one memory it promises against another with
the same regions and the same bytes outside the free stack, because its promise about the bytes
it does not change speaks only of addresses outside the free stack. -/
theorem Represents.of_agree {free : Nat → Bool} {mem mem' : Memory}
    (regions : mem'.regions = mem.regions)
    (outside : ∀ addr, free addr = false → mem'.bytes addr = mem.bytes addr)
    {width : Core.Width} {sig : Core.Sig} {conv : Convention} {words : List Nat}
    {spans : List Span} {result : Core.CallResult} {out : CallOutcome width.bits}
    (represents : Lower.Represents width free sig conv words mem' spans result out) :
    Lower.Represents width free sig conv words mem spans result out where
  world := represents.world
  result := represents.result
  finals := represents.finals
  untouched := by
    obtain ⟨sameRegions, keeps⟩ := represents.untouched
    exact ⟨sameRegions.trans regions, fun addr notFree apart => by
      rw [keeps addr notFree apart, outside addr notFree]⟩

/-! ## The chain -/

/-- The stack a call from `rsp` may use, the `need` bytes below its return address, which is
the free stack of `Lower.Realises` for the call. -/
def callStack (rsp : BitVec 64) (need : Nat) : Nat → Bool :=
  Backend.inRange (rsp.toNat + 8 - need) need

/-- The Flat context in which the compiled functions run on the machine `env`, with the calls
meaning `calls`. -/
def flatCtx (env : X64.MachEnv) (calls : CallEnv 64) : Flat.Ctx 64 :=
  { env := calls, oracle := env.oracle, syscalls := env.syscalls }

/-- The code at `addr` realises the Core meaning `core` of a function with signature `sig`, using
`need` bytes of stack and, when `cost` is a number, at most that many instructions: from every
entry under the C convention with the code pieces `code` in place and no byte undefined, whose
memory, as Lin views it with the call's stack hidden, represents the Core arguments, and for which
the Core call gives back a result, the machine returns with an outcome that represents the result,
or ends the process on the way, and its stack pointer stays within the call's stack. This is a
`Prop`. -/
def RealisesCore (env : X64.MachEnv) (code : List Backend.CodePiece) (addr need : Nat)
    (cost : Option Nat) (sig : Core.Sig) (core : Core.FnMeaning) : Prop :=
  ∀ (entry : X64.MachState) (rsp retAddr : BitVec 64) (args : List (BitVec 64))
    (linMem : Memory) (hidden : Nat → Bool) (conv : Convention) (vals : List Core.Val)
    (result : Core.CallResult),
    X64.CodeIn env entry.mem code →
    X64.EntryOk addr args retAddr need entry rsp →
    Backend.MemView linMem entry.mem (fun a => hidden a || callStack rsp need a) →
    (∀ addr, entry.undef addr = false) →
    Convention.ofSig .w64 sig = .ok conv →
    (callView .w64 sig conv vals (args.map BitVec.toNat) linMem).represents = true →
    core vals entry.world = some result →
    ∃ (outcome : CallOutcome 64) (steps : Nat) (final : X64.MachState),
      Lower.Represents .w64 (callStack rsp need) sig conv (args.map BitVec.toNat) linMem
        (callView .w64 sig conv vals (args.map BitVec.toNat) linMem).spans result outcome ∧
      X64.stepN env steps entry = some final ∧
      (X64.ExitOk entry rsp retAddr need hidden outcome final ∨ X64.ExitedEarly outcome final) ∧
      X64.RspWithin env entry steps (rsp.toNat + 8 - need) (rsp.toNat + 8) ∧
      ∀ bound, cost = some bound → steps ≤ bound

/-- How one Core function was compiled and placed, and what `Lower.Statement` assumes of it at
every entry: lowered to `flatFn`, compiled from there as `FlatCompiled` says, and, for every
aligned entry with room for its stack, its data block placed and its callees, C functions and
system calls meeting `Lower.Premises`. This is proof-only evidence. -/
structure CoreCompiled (core : Core.Ctx) (f : Core.Fn) (flatFn : Flat.Fn)
    (allocated : Lin.Fn (Lin.Loc X64.Reg)) (env : X64.MachEnv) (placement : Backend.Placement)
    (calls : CallEnv 64) : Prop where
  /-- `lower` accepts the function -/
  lowered : Lower.lowerFn .w64 f = .ok flatFn
  /-- the stages after `lower` accept it and its bytes are placed -/
  compiled : FlatCompiled flatFn allocated env placement
  /-- the premises of `Lower.Statement` hold at every entry -/
  premises : ∀ rsp : BitVec 64, (rsp.toNat + 8) % 16 = 0 →
    X64.stackNeed placement allocated ≤ rsp.toNat →
    Lower.Premises .w64 core (flatCtx env calls) f flatFn
      (X64.dataAddrAt (X64.Frame.ofFn allocated) rsp)
      (callStack rsp (X64.stackNeed placement allocated))

/-- A frame's data block lies inside the stack the frame occupies. -/
theorem Frame.data_le_stackBytes (frame : X64.Frame) :
    frame.dataOffset + frame.dataBytes ≤ frame.stackBytes := by
  simp only [Backend.Frame.stackBytes, Backend.Frame.rbpOffset, Backend.Frame.bodyBytes, Backend.roundUp16]
  omega

/-- The stack a compiled function needs holds its own frame. -/
theorem stackBytes_le_stackNeed (placement : Backend.Placement) (fn : Lin.Fn (Lin.Loc X64.Reg)) :
    (X64.Frame.ofFn fn).stackBytes ≤ X64.stackNeed placement fn :=
  Nat.le_add_right _ _

/-- The data block of a call lies in the call's stack. -/
theorem dataBlock_in_callStack {frame : X64.Frame} {rsp : BitVec 64} {need : Nat}
    (fits : frame.stackBytes ≤ need) (room : need ≤ rsp.toNat) {addr : Nat}
    (above : X64.dataAddrAt frame rsp ≤ addr)
    (below : addr < X64.dataAddrAt frame rsp + frame.dataBytes) : callStack rsp need addr = true := by
  have inside := Frame.data_le_stackBytes frame
  simp only [X64.dataAddrAt] at above below
  simp only [callStack, Backend.inRange, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The data block of a call ends below `2 ^ 64`, under the saved registers and the return
address of its frame. -/
theorem dataBlock_below {frame : X64.Frame} {rsp : BitVec 64} {need : Nat}
    (fits : frame.stackBytes ≤ need) (room : need ≤ rsp.toNat) :
    X64.dataAddrAt frame rsp + frame.dataBytes ≤ 2 ^ 64 := by
  have := frame.data_below_saved
  have := rsp.isLt
  simp only [X64.dataAddrAt, Backend.Frame.stackBytes, Backend.Frame.rbpOffset] at *
  omega

/-- The machine code of a compiled Core function realises the function's Core meaning, when the
symbols it calls realise theirs. `Lower.Statement`, applied to the caller's memory with the data
block's bytes taken from the machine, gives a Flat run that represents the Core result, and
`flat_realises` gives a machine run that ends as that Flat run does. The two memories differ only
in the data block, which lies in the call's stack, where the caller's memory has no region. -/
theorem core_realises (lower : Lower.Statement)
    {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn} {allocated : Lin.Fn (Lin.Loc X64.Reg)}
    {env : X64.MachEnv} {placement : Backend.Placement} {calls : CallEnv 64}
    (compiled : CoreCompiled core f flatFn allocated env placement calls)
    (callees : X64.CalleesRealise env placement calls (Backend.callSyms allocated.code)) :
    RealisesCore env placement.code placement.codeBase (X64.stackNeed placement allocated) none
      f.sig (f.meaning core) := by
  intro entry rsp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents coreReturns
  -- the frame, the data block and the memory Flat runs on
  let need : Nat := X64.stackNeed placement allocated
  let frame : X64.Frame := X64.Frame.ofFn allocated
  let dataAddr : Nat := X64.dataAddrAt frame rsp
  let flatMem : Memory := Backend.withMachineBlock linMem entry.mem dataAddr frame.dataBytes
  have inBlock : ∀ addr, dataAddr ≤ addr → addr < dataAddr + frame.dataBytes →
      callStack rsp need addr = true :=
    fun _ => dataBlock_in_callStack (stackBytes_le_stackNeed placement allocated)
      entryOk.stackRoom.1
  -- an address outside the call's stack is outside the block, where the memories agree
  have outside : ∀ addr, callStack rsp need addr = false → flatMem.bytes addr = linMem.bytes addr := by
    intro addr notFree
    have notBlock : ¬ (dataAddr ≤ addr ∧ addr < dataAddr + frame.dataBytes) := fun ⟨above, below⟩ =>
      by simp [inBlock addr above below] at notFree
    simp only [flatMem, Backend.withMachineBlock, if_neg notBlock]
  -- an address the caller's memory covers is outside the call's stack
  have notStack : ∀ addr, linMem.readable addr 1 = true → callStack rsp need addr = false := by
    intro addr readable
    have hiddenNot := (view.readable addr readable).2
    simp only [Bool.or_eq_false_iff] at hiddenNot
    exact hiddenNot.2
  have agree : AgreeAccessible linMem flatMem :=
    { regions := rfl, bytes := fun addr readable => outside addr (notStack addr readable) }
  have sameView := agree.callView .w64 f.sig conv vals (args.map BitVec.toNat)
  have noRegion : ∀ addr, callStack rsp need addr = true →
      (flatMem.regions.any fun region => region.contains addr) = false := by
    intro addr free
    cases covered : flatMem.regions.any fun region => region.contains addr
    · rfl
    · have readable : linMem.readable addr 1 = true := by
        rw [Memory.readable_one]; exact covered
      simp [notStack addr readable] at free
  -- lower gives a Flat run whose outcome represents the Core result
  have premises := compiled.premises rsp entryOk.aligned entryOk.stackRoom.1
  obtain ⟨out, ⟨fuel, cost, ran⟩, outRepresents⟩ :=
    lower .w64 core (flatCtx env calls) f flatFn dataAddr (callStack rsp need) compiled.lowered
      premises conv convOk vals entry.world result (args.map BitVec.toNat) flatMem
      (fun word mem => by
        obtain ⟨arg, -, rfl⟩ := List.mem_map.mp mem
        exact arg.isLt)
      (by rw [sameView]; exact represents) noRegion coreReturns
  have argsBack : (args.map BitVec.toNat).map (BitVec.ofNat Core.Width.w64.bits) = args := by
    conv => rhs; rw [← List.map_id args]
    simp only [List.map_map]
    exact List.map_congr_left fun arg _ => by simp [Core.Width.w64]
  rw [argsBack] at ran
  -- selection gives a machine run that ends as the Flat run does
  obtain ⟨steps, final, stepped, exit, within⟩ :=
    flat_realises compiled.compiled callees entry rsp retAddr args linMem hidden out codeIn
      entryOk
      view defined ⟨fuel, ⟨out, cost⟩, ran, rfl⟩
  rw [sameView] at outRepresents
  exact ⟨out, steps, final, Represents.of_agree (mem := linMem) (mem' := flatMem) rfl outside outRepresents,
    stepped, exit, within, fun _ none => by cases none⟩

end Millipede.Link
