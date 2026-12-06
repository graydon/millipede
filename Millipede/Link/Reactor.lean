module

public import Millipede.Link.Stub
public import Millipede.Link.CoreChain
public import Millipede.Object.LoaderProofs

/-!
# The reactor simulated by the machine

`reactorSim` proves `Pending.ReactorSim.Statement` for x86-64 Linux from `ReactorCode.Statement`,
which says what the build and the loader place: the reactor's code at the entry, patched to reach
`init` and `step`, and the code of `init` and `step`, which realises their Core meanings within
their declared stack and cost. The simulation matches the reactor before `init` with the state
Linux starts the program in, the reactor between calls of `step` with the machine at the loop's
label, the root in the reactor's frame, and an ended reactor with an ended machine.

Each call of `init` or `step` is answered by the reactor's own instructions, which
`Millipede.Link.Stub` runs, and the callee's run, which its realisation gives. The callee returns
with the root's final value in the frame, or ends the process on the way, and the process ends at
the first event that ends it, by `stepN_events`, as the source reactor cuts the call's events.
-/

@[expose] public section

namespace Millipede.Link

open X64

/-! ## A call of `init` or `step` from the reactor -/

/-- What the root's value shows of a memory that holds only the root: the encoding of the root at
its address, which the call may write. -/
def rootView (mem : Memory) (addr bytes : Nat) : Memory :=
  { bytes := mem.bytes, regions := [{ base := addr, size := bytes, writable := true }] }

/-- What a call of a function of the reactor's signature shows when the root's address is its
argument and the root's bytes hold its value: the argument represents the root, and the one span
is the root's. -/
theorem callView_root {rootTy : Core.Ty} {root : Core.Val} {bytes : List UInt8} {mem : Memory}
    {addr : Nat} (encoded : rootTy.encode .w64 root = some bytes)
    (held : mem.readBytes addr bytes.length = bytes) (writable : mem.writable addr bytes.length = true) :
    Lower.callView .w64 { params := [.ref true rootTy], result := .unit } reactorConvention [root]
        [addr] mem = ⟨true, [⟨addr, bytes.length, true⟩]⟩ := by
  simp [Lower.callView, Lower.argsView, Lower.paramView, Lower.holdsBytes, encoded, held, writable,
    reactorConvention, Lower.paramWords, Lower.hiddenSpan, Lower.exclusiveApart,
    Lower.Convention.argWords, Lower.ParamClass.wordCount]

/-- Memory holds the final value of the root, the one exclusive reference of the reactor's
signature, when it holds its encoding at the root's span. -/
theorem finalsRepresent_root {rootTy : Core.Ty} {mem : Memory} {span : Lower.Span}
    {root : Core.Val}
    (represents : Lower.finalsRepresent .w64 mem [.ref true rootTy] [span] [root] = true) :
    ∃ bytes, rootTy.encode .w64 root = some bytes ∧ mem.readBytes span.addr bytes.length = bytes := by
  simp only [Lower.finalsRepresent, ite_true, Bool.and_eq_true] at represents
  obtain ⟨found, -⟩ := represents
  split at found
  · rename_i bytes encoded
    exact ⟨bytes, encoded, by simpa using found⟩
  · cases found

/-- Two memories that hold the same bytes at a run read the same bytes there. -/
theorem Memory.readBytes_congr {mem mem' : Memory} {addr count : Nat}
    (same : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    mem'.readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes]
  exact List.map_congr_left fun i member => same i (List.mem_range.mp member)

/-- A callee of the reactor: its symbol, where its code sits, the stack and the instructions a
call of it may take, and its Core meaning. This is data, with a proof-only meaning. -/
structure Callee where
  /-- the symbol -/
  sym : String
  /-- the address of its code -/
  addr : Nat
  /-- the stack bytes a call may use below the root, its return address included -/
  need : Nat
  /-- the instructions a call may take, when they are bounded by a number -/
  cost : Option Nat
  /-- its Core meaning -/
  meaning : Core.FnMeaning

/-- What the reactor needs of a callee whose parameter is the root of type `rootTy`: the call
reaches its code, which realises its meaning, and the root passes by reference. This is
proof-only evidence. -/
structure Callee.Ok (callee : Callee) (layout : ReactorLayout) (rootTy : Core.Ty) : Prop where
  /-- the call reaches the code within the stack -/
  call : layout.CallOk callee.sym callee.addr callee.need
  /-- the code realises the meaning -/
  realises : RealisesCore layout.env layout.placement.code callee.addr callee.need callee.cost
    { params := [.ref true rootTy], result := .unit } callee.meaning
  /-- the root passes by reference -/
  conv : Lower.Convention.ofSig .w64 { params := [.ref true rootTy], result := .unit } =
    .ok reactorConvention
  /-- the root's size is the reactor's -/
  size : rootTy.size .w64 = layout.stub.rootBytes

/-- A run whose states keep `rsp` within bounds keeps it within wider bounds. -/
theorem RspWithin.widen {env : MachEnv} {state : MachState} {steps low high low' high' : Nat}
    (within : RspWithin env state steps low high) (lower : low' ≤ low) (higher : high ≤ high') :
    RspWithin env state steps low' high' := by
  intro k reached le run
  obtain ⟨rsp, held, above, below⟩ := within k reached le run
  exact ⟨rsp, held, by omega, by omega⟩

/-- How a call of `init` or `step` from the reactor ends: back after the call, inside the reactor's
frame, with the call's events and the root's final value in the frame, or with the process
ended at a prefix of the call's events. This is a `Prop`. -/
def CallEnds (layout : ReactorLayout) (rootTy : Core.Ty) (pc : Nat) (r : Core.CallResult)
    (final : MachState) : Prop :=
  (layout.InFrame final ∧ final.rip = layout.addr (pc + 2) ∧ final.world = r.world ∧
    ∀ root', r.finals = [root'] → ∃ bytes, rootTy.encode .w64 root' = some bytes ∧
      final.mem.readBytes layout.rootAddr bytes.length = bytes) ∨
  (final.exitStatus.isSome ∧ final.world <+: r.world)

/-- **A call of the reactor is answered by the callee's run.** From a state inside the reactor's
frame at the move before a call, with the root's encoding in the frame, the machine moves the
root's address, calls, and runs the callee to a return after the call or to the end of the
process, as `CallEnds` says, within the callee's cost and two more instructions, keeping `rsp`
within the callee's stack and the root's address. -/
theorem call_answers {layout : ReactorLayout} (placed : layout.Placed) {rootTy : Core.Ty}
    {callee : Callee} (ok : callee.Ok layout rootTy) {state : MachState} {pc : Nat}
    (frame : layout.InFrame state) (rip : state.rip = layout.addr pc)
    (moveAt : layout.instrs[pc]? = some (.movRR .rdi .rsp))
    (callAt : layout.instrs[pc + 1]? = some (.call callee.sym)) {root : Core.Val}
    {bytes : List UInt8} (encoded : rootTy.encode .w64 root = some bytes)
    (held : state.mem.readBytes layout.rootAddr bytes.length = bytes) {r : Core.CallResult}
    (called : callee.meaning [root] state.world = some r) :
    ∃ (steps : Nat) (final : MachState), 0 < steps ∧ stepN layout.env steps state = some final ∧
      (∀ c, callee.cost = some c → steps ≤ 2 + c) ∧
      RspWithin layout.env state steps (layout.rootAddr - callee.need) layout.rootAddr ∧
      CallEnds layout rootTy pc r final := by
  have frameFits := placed.frame
  have below := placed.below
  have fits := ok.call.fits
  have above := ok.call.above
  have room := ok.call.room
  have rootBelow : layout.rootAddr ≤ layout.stackTop := by
    simp only [ReactorLayout.rootAddr]; omega
  have rootNat : (BitVec.ofNat 64 layout.rootAddr).toNat = layout.rootAddr := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have length : bytes.length = layout.stub.rootBytes :=
    (Core.Layout.roundTrip .w64 rootTy root bytes encoded).1.trans ok.size
  have rootFits : layout.rootAddr + layout.stub.rootBytes ≤ layout.stackTop := by
    simp only [ReactorLayout.rootAddr, reactorStack, rootReserve, roundUp16] at frameFits ⊢; omega
  obtain ⟨first, entry, positive, fewer, entered, entryOk, world1, defined1, regions1, regsKept, bytesKept,
    within1⟩ := call_enters placed frame rip moveAt callAt ok.call
  -- the callee's view: the root alone, which lies above the callee's stack
  let rsp : BitVec 64 := BitVec.ofNat 64 layout.rootAddr - 8
  have rspTop : rsp.toNat + 8 = layout.rootAddr := by
    simp only [rsp]; rw [toNat_sub_eight (by omega), rootNat]; omega
  let linMem : Memory := rootView entry.mem layout.rootAddr layout.stub.rootBytes
  have inRoot : ∀ a, linMem.readable a 1 = true →
      layout.rootAddr ≤ a ∧ a < layout.rootAddr + layout.stub.rootBytes := by
    intro a readable
    simpa [linMem, rootView, Memory.readable, Region.contains] using readable
  have stackEntry : entry.mem.writable layout.stackLow (layout.stackTop - layout.stackLow) = true := by
    simpa [Memory.writable, regions1] using frame.stack
  have machWritable : ∀ a, layout.rootAddr ≤ a → a < layout.rootAddr + layout.stub.rootBytes →
      entry.mem.writable a 1 = true :=
    fun a lo hi => Memory.writable_sub stackEntry (by omega) (by omega)
  have view : MemView linMem entry.mem (fun a => false || callStack rsp callee.need a) := by
    refine ⟨fun _ _ => rfl, fun a readable => ?_, fun a writable => ?_⟩
    · obtain ⟨lo, hi⟩ := inRoot a readable
      refine ⟨Memory.readable_of_writable (machWritable a lo hi), ?_⟩
      simp only [callStack, X64.inRange, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · obtain ⟨lo, hi⟩ := inRoot a (Memory.readable_of_writable writable)
      exact machWritable a lo hi
  have heldEntry : linMem.readBytes layout.rootAddr bytes.length = bytes := by
    exact (Memory.readBytes_congr (mem' := linMem) (mem := state.mem)
      fun i _ => bytesKept (layout.rootAddr + i) (Nat.le_add_right _ _)).trans held
  have writableRoot : linMem.writable layout.rootAddr bytes.length = true := by
    simp [linMem, rootView, Memory.writable, Region.contains, length]
  have viewIs := callView_root (rootTy := rootTy) encoded heldEntry writableRoot
  have argsNat : [BitVec.ofNat 64 layout.rootAddr].map BitVec.toNat = [layout.rootAddr] := by
    simp [rootNat]
  obtain ⟨outcome, second, final, represents, ran, exit, within2, cost2⟩ :=
    ok.realises entry rsp (layout.addr (pc + 2)) [BitVec.ofNat 64 layout.rootAddr] linMem
      (fun _ => false) reactorConvention [root] r
      (CodeIn.of_kept frame.code (MemKept.of_stepN first entered)) entryOk view defined1 ok.conv
      (by rw [argsNat, viewIs]) (by rw [world1]; exact called)
  rw [argsNat, viewIs] at represents
  refine ⟨first + second, final, by omega, by rw [stepN_add, entered, Option.bind_some]; exact ran,
    fun c costIs => by have := cost2 c costIs; omega, ?_, ?_⟩
  · refine RspWithin.append (RspWithin.widen within1 (by omega) (Nat.le_refl _)) entered ?_
    rw [rspTop] at within2
    exact within2
  · rcases exit with returned | ended
    · refine Or.inl ⟨⟨returned.running, ?_, fun reg member => ?_, ?_, returned.defined, ?_⟩,
        returned.rip, returned.world.trans represents.world, fun root' finals => ?_⟩
      · rw [returned.rspPopped]
        simp [rsp, BitVec.sub_add_cancel]
      · have notRsp : reg ≠ .rsp := by
          simp [calleeSaved] at member; rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have notRdi : reg ≠ .rdi := by
          simp [calleeSaved] at member; rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [returned.saved reg member, regsKept reg notRsp notRdi]
        exact frame.saved reg member
      · simpa [Memory.writable, returned.regions] using stackEntry
      · exact CodeIn.of_kept frame.code (MemKept.of_stepN _
          (by rw [stepN_add, entered, Option.bind_some]; exact ran))
      · have finalsHeld := represents.finals
        rw [finals] at finalsHeld
        obtain ⟨bytes', encoded', held'⟩ := finalsRepresent_root finalsHeld
        refine ⟨bytes', encoded', ?_⟩
        refine Eq.trans (Memory.readBytes_congr (mem := outcome.mem) fun i _ => ?_) held'
        rw [returned.mem _ (by simp only [X64.inRange, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]; omega)]
        rfl
    · exact Or.inr ⟨ended.ended, represents.world ▸ ended.eventsPrefix⟩

end Millipede.Link
