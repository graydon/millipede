module

public import Millipede.Link.CoreChain

/-!
# The canonical call environment

A compiled function calls the other functions of the program by symbol. Its Flat and Lin
meanings take the meaning of each call from a call environment, a function from the world, the
argument words and the memory to what the call leaves behind, and `Lower.Statement` and
`X64.Select.Statement` both assume that the callees realise their meanings in one such
environment. Composing the functions of a program needs one environment that the machine code of
every callee realises and that realises every callee's Core meaning.

`canonicalCalls` is that environment. For a call of a function whose Core meaning is known, it
reads the Core arguments back from the words and memory, gives up unless they represent the
arguments as `Lower.callView` requires, runs the Core meaning, and builds the outcome the Core
result determines: the result's words, and the memory of the call with the final values of the
exclusive references and slices and the result written where they go. Nothing else of the memory
changes, which is what `Lower.Represents` promises of every call outside its free stack, so the
machine's outcome of a callee and the canonical one agree wherever a caller can see.

`canonicalCalls_keepsRegions` and `canonicalCalls_appends` prove two of the facts
`X64.CalleesRealise` asks of an environment.
-/

@[expose] public section

namespace Millipede.Link

open Millipede.Lower

/-! ## Reading the arguments back -/

/-- The little-endian bytes of the low `count` bytes of a number. -/
def natToBytes : Nat → Nat → List UInt8
  | _, 0 => []
  | value, count + 1 => UInt8.ofNat value :: natToBytes (value / 256) count

/-- The Core value that the words `words` of one parameter of type `ty` and class `cls` stand
for, read from memory for a reference or a slice. -/
def decodeParam (width : Core.Width) (mem : Memory) : ParamClass → Core.Ty → List Nat →
    Option Core.Val
  | .none, _, [] => some .unit
  | .word _, ty, [word] => ty.decode width (natToBytes word (ty.size width))
  | .ref, .ref _ target, [addr] => target.decode width (mem.readBytes addr (target.size width))
  | .slice, .slice _ elem, [addr, len] =>
    (Core.Ty.arr elem len).decode width (mem.readBytes addr ((Core.Ty.arr elem len).size width))
  | _, _, _ => none

/-- The Core arguments that the words of a call stand for, parameter by parameter, as
`Lower.argsView` splits the words. -/
def decodeArgs (width : Core.Width) (mem : Memory) : List ParamClass → List Core.Ty → List Nat →
    Option (List Core.Val)
  | [], [], [] => some []
  | cls :: classes, ty :: tys, words => do
    let value ← decodeParam width mem cls ty (words.take cls.wordCount)
    let rest ← decodeArgs width mem classes tys (words.drop cls.wordCount)
    return value :: rest
  | _, _, _ => none

/-! ## The outcome a Core result determines -/

/-- The memory with the final values of the exclusive references and slices among parameters of
types `tys` written over their spans, in the order `Lower.finalsRepresent` reads them. -/
def writeFinals (width : Core.Width) (mem : Memory) : List Core.Ty → List Span → List Core.Val →
    Option Memory
  | [], _, _ => some mem
  | ty :: tys, spans, finals =>
    match ty, spans, finals with
    | .ref true target, span :: spans', final :: finals' => do
      let bytes ← target.encode width final
      writeFinals width (mem.writeBytes span.addr bytes) tys spans' finals'
    | .ref false _, _ :: spans', finals => writeFinals width mem tys spans' finals
    | .slice true elem, span :: spans', final@(.agg elems) :: finals' => do
      let bytes ← (Core.Ty.arr elem elems.length).encode width final
      writeFinals width (mem.writeBytes span.addr bytes) tys spans' finals'
    | .slice false _, _ :: spans', finals => writeFinals width mem tys spans' finals
    | .ref _ _, _, _ => none
    | .slice _ _, _, _ => none
    | _, spans, finals => writeFinals width mem tys spans finals

/-- The result words a Core result determines and the memory after its bytes go through the
hidden pointer, if the convention passes one, starting from the memory `written`. -/
def placeResult (width : Core.Width) (sig : Core.Sig) (conv : Convention) (words : List Nat)
    (written : Memory) (result : Core.Val) : Option (List (BitVec 64) × Memory) :=
  match conv.result, sig.result.encode width result, words.head? with
  | .none, _, _ => some ([], written)
  | .words count _, some bytes, _ =>
    some ((List.range count).map (fun k =>
      BitVec.ofNat 64 (Core.Layout.bytesToNat (Core.Layout.window bytes (8 * k) 8))), written)
  | .hidden _, some bytes, some addr => some ([BitVec.ofNat 64 addr], written.writeBytes addr bytes)
  | _, _, _ => none

/-- The outcome of a call that the Core result `result` determines: the result's words or its
bytes through the hidden pointer, the memory with the finals written, and the result's world. -/
def canonicalOutcome (width : Core.Width) (sig : Core.Sig) (conv : Convention)
    (words : List Nat) (mem : Memory) (spans : List Span) (result : Core.CallResult) :
    Option (CallOutcome 64) := do
  let written ← writeFinals width mem sig.params spans result.finals
  let placed ← placeResult width sig conv words written result.result
  return { results := placed.1, mem := placed.2, world := result.world }

/-- The canonical call environment of Core meanings `core` for functions of signatures `sigs`:
a call reads its Core arguments back, which must be represented as `Lower.callView` requires,
runs the Core meaning, whose world must extend the call's, and gives the outcome the result
determines. Any other call is stuck. -/
def canonicalCalls (width : Core.Width) (core : Core.Env) (sigs : String → Option Core.Sig) :
    CallEnv 64 := fun sym world args mem => do
  let sig ← sigs sym
  let conv ← (Convention.ofSig width sig).toOption
  let words : List Nat := args.map BitVec.toNat
  let vals ← decodeArgs width mem conv.params sig.params (paramWords conv words)
  let view : CallView := callView width sig conv vals words mem
  if !view.represents then none
  let result ← core sym vals world
  if !world.isPrefixOf result.world then none
  canonicalOutcome width sig conv words mem view.spans result

/-! ## What the environment keeps -/

/-- Writing bytes keeps the regions. -/
@[simp] theorem Memory.writeBytes_regions (mem : Memory) (addr : Nat) (data : List UInt8) :
    (mem.writeBytes addr data).regions = mem.regions := rfl

/-- Writing the finals keeps the regions. -/
theorem writeFinals_regions {width : Core.Width} :
    ∀ {mem written : Memory} {tys : List Core.Ty} {spans : List Span} {finals : List Core.Val},
      writeFinals width mem tys spans finals = some written → written.regions = mem.regions
  | mem, written, [], spans, finals, h => by
    simp only [writeFinals, Option.some.injEq] at h
    rw [h]
  | mem, written, ty :: tys, spans, finals, h => by
    unfold writeFinals at h
    split at h <;> first
      | (simp only [bind, Option.bind_eq_some_iff] at h
         obtain ⟨_, _, h⟩ := h
         exact (writeFinals_regions h).trans (Memory.writeBytes_regions _ _ _))
      | exact writeFinals_regions h
      | cases h

/-- Placing the result keeps the regions. -/
theorem placeResult_regions {width : Core.Width} {sig : Core.Sig} {conv : Convention}
    {words : List Nat} {written : Memory} {result : Core.Val}
    {placed : List (BitVec 64) × Memory}
    (h : placeResult width sig conv words written result = some placed) :
    placed.2.regions = written.regions := by
  unfold placeResult at h
  split at h <;> first | (cases h; rfl) | (cases h; simp) | cases h

/-- What a call of the canonical environment gives is the outcome of a Core result of a
represented call whose world extends the call's. -/
theorem canonicalCalls_some {width : Core.Width} {core : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String} {world : World} {args : List (BitVec 64)}
    {mem : Memory} {outcome : CallOutcome 64}
    (call : canonicalCalls width core sigs sym world args mem = some outcome) :
    ∃ (sig : Core.Sig) (conv : Convention) (vals : List Core.Val) (result : Core.CallResult),
      world <+: result.world ∧
      canonicalOutcome width sig conv (args.map BitVec.toNat) mem
        (callView width sig conv vals (args.map BitVec.toNat) mem).spans result = some outcome := by
  simp only [canonicalCalls, bind, Option.bind_eq_some_iff, Except.toOption] at call
  obtain ⟨sig, -, conv, -, vals, -, rest⟩ := call
  split at rest
  · cases rest
  · simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨result, -, rest⟩ := rest
    split at rest
    · cases rest
    · rename_i extending
      refine ⟨sig, conv, vals, result, ?_, rest⟩
      simpa [List.isPrefixOf_iff_prefix] using extending

/-- The outcome a Core result determines has the result's world and the regions of the memory
the call starts from. -/
theorem canonicalOutcome_facts {width : Core.Width} {sig : Core.Sig} {conv : Convention}
    {words : List Nat} {mem : Memory} {spans : List Span} {result : Core.CallResult}
    {outcome : CallOutcome 64}
    (h : canonicalOutcome width sig conv words mem spans result = some outcome) :
    outcome.world = result.world ∧ outcome.mem.regions = mem.regions := by
  simp only [canonicalOutcome, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨written, writtenOk, placed, placedOk, rfl⟩ := h
  exact ⟨rfl, (placeResult_regions placedOk).trans (writeFinals_regions writtenOk)⟩

/-- A call of the canonical environment keeps the regions of the memory it starts from. -/
theorem canonicalCalls_keepsRegions {width : Core.Width} {core : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String} {world : World} {args : List (BitVec 64)}
    {mem : Memory} {outcome : CallOutcome 64}
    (call : canonicalCalls width core sigs sym world args mem = some outcome) :
    outcome.mem.regions = mem.regions := by
  obtain ⟨_, _, _, _, -, h⟩ := canonicalCalls_some call
  exact (canonicalOutcome_facts h).2

/-- A call of the canonical environment extends the world it starts from. -/
theorem canonicalCalls_appends {width : Core.Width} {core : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String} {world : World} {args : List (BitVec 64)}
    {mem : Memory} {outcome : CallOutcome 64}
    (call : canonicalCalls width core sigs sym world args mem = some outcome) :
    world <+: outcome.world := by
  obtain ⟨_, _, _, _, extending, h⟩ := canonicalCalls_some call
  rw [(canonicalOutcome_facts h).1]
  exact extending

end Millipede.Link
