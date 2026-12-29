module

public import Millipede.Link.CoreChain
import Millipede.Core.LayoutProofs

/-!
# The canonical call environment

A compiled function calls the other functions of the program by symbol. Its Flat and Lin
meanings take the meaning of each call from a call environment, a function from the world, the
argument words and the memory to what the call leaves behind, and `Lower.Statement` and
`SelTarget.SelectCorrect` both assume that the callees realise their meanings in one such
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
`SelTarget.CalleesRealise` asks of an environment. `decodeArgs_of_represents` shows that the arguments
read back are the ones the words represent, which the proof that the environment realises the
Core meanings starts from.
-/

namespace Millipede.Link

open Millipede.Lower

/-! ## Reading the arguments back -/

/-- The little-endian bytes of the low `count` bytes of a number. -/
@[expose]
public def natToBytes : Nat → Nat → List UInt8
  | _, 0 => []
  | value, count + 1 => UInt8.ofNat value :: natToBytes (value / 256) count

/-- The Core value that the words `words` of one parameter of type `ty` and class `cls` stand
for, read from memory for a reference or a slice. -/
@[expose]
public def decodeParam (width : Core.Width) (mem : Memory) :
    ParamClass → Core.Ty → List Nat → Option Core.Val
  | .none, _, [] => some .unit
  | .word bytes, ty, [word] =>
    if bytes = ty.size width then ty.decode width (natToBytes word bytes) else none
  | .wide, ty, [low, high] =>
    ty.decode width (natToBytes low width.bytes ++ natToBytes high width.bytes)
  | .ref, .ref _ target, [addr] => target.decode width (mem.readBytes addr (target.size width))
  | .slice, .slice _ elem, [addr, len] =>
    (Core.Ty.arr elem len).decode width (mem.readBytes addr ((Core.Ty.arr elem len).size width))
  | _, _, _ => none

/-- The Core arguments that the words of a call stand for, parameter by parameter, as
`Lower.argsView` splits the words. -/
@[expose]
public def decodeArgs (width : Core.Width) (mem : Memory) :
    List ParamClass → List Core.Ty → List Nat → Option (List Core.Val)
  | [], [], [] => some []
  | cls :: classes, ty :: tys, words => do
    let value ← decodeParam width mem cls ty (words.take cls.wordCount)
    let rest ← decodeArgs width mem classes tys (words.drop cls.wordCount)
    return value :: rest
  | _, _, _ => none

/-! ## The outcome a Core result determines -/

/-- The memory with the final values of the exclusive references and slices among parameters of
types `tys` written over their spans, in the order `Lower.finalsRepresent` reads them. -/
@[expose]
public def writeFinals (width : Core.Width) (mem : Memory) :
    List Core.Ty → List Span → List Core.Val → Option Memory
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
@[expose]
public def placeResult (width : Core.Width) (sig : Core.Sig) (conv : Convention) (words : List Nat)
    (written : Memory) (result : Core.Val) : Option (List (BitVec width.bits) × Memory) :=
  match conv.result, sig.result.encode width result, words.head? with
  | .none, _, _ => some ([], written)
  | .words count _, some bytes, _ =>
    some
      ((Lower.resultWordsFor width sig.result bytes count).map (BitVec.ofNat width.bits), written)
  | .hidden _, some bytes, some addr =>
    some ([BitVec.ofNat width.bits addr], written.writeBytes addr bytes)
  | _, _, _ => none

/-- The outcome of a call that the Core result `result` determines: the result's words or its
bytes through the hidden pointer, the memory with the finals written, and the result's world. -/
@[expose]
public def canonicalOutcome (width : Core.Width) (sig : Core.Sig) (conv : Convention)
    (words : List Nat) (mem : Memory) (spans : List Span) (result : Core.CallResult) :
    Option (CallOutcome width.bits) := do
  let written ← writeFinals width mem sig.params spans result.finals
  let placed ← placeResult width sig conv words written result.result
  return { results := placed.1, mem := placed.2, world := result.world }

/-- The canonical call environment of Core meanings `core` for functions of signatures `sigs`:
a call reads its Core arguments back, which must be represented as `Lower.callView` requires,
runs the Core meaning, whose world must extend the call's, and gives the outcome the result
determines. Any other call is stuck. -/
@[expose]
public def canonicalCalls (width : Core.Width) (core : Core.Env) (sigs : String → Option Core.Sig) :
    CallEnv width.bits := fun sym world args mem => do
  let sig ← sigs sym
  let conv ← (Convention.ofSig width sig).toOption
  let words : List Nat := args.map BitVec.toNat
  let vals ← decodeArgs width mem conv.params sig.params (paramWords conv words)
  let view : CallView := callView width sig conv vals words mem
  if !view.represents then
    none
  let result ← core sym vals world
  if !world.isPrefixOf result.world then
    none
  canonicalOutcome width sig conv words mem view.spans result

/-! ## What the environment keeps -/

/-- Writing bytes keeps the regions. -/
@[simp]
public theorem Memory.writeBytes_regions (mem : Memory) (addr : Nat) (data : List UInt8) :
    (mem.writeBytes addr data).regions = mem.regions :=
  rfl

/-- Writing the finals keeps the regions. -/
public theorem writeFinals_regions {width : Core.Width} :
    ∀ {mem written : Memory} {tys : List Core.Ty} {spans : List Span} {finals : List Core.Val},
      writeFinals width mem tys spans finals = some written → written.regions = mem.regions
  | mem, written, [], spans, finals, h => by
    cases h
    rfl
  | mem, written, ty :: tys, spans, finals, h => by
    unfold writeFinals at h
    split at h <;>
      first
      | ( simp only [bind, Option.bind_eq_some_iff] at h
          obtain ⟨_, _, h⟩ := h
          exact (writeFinals_regions h).trans (Memory.writeBytes_regions _ _ _))
      | exact writeFinals_regions h
      | cases h

/-- Placing the result keeps the regions. -/
public theorem placeResult_regions {width : Core.Width} {sig : Core.Sig} {conv : Convention} :
    ∀ {words : List Nat} {written : Memory} {result : Core.Val}
      {placed : List (BitVec width.bits) × Memory},
      placeResult width sig conv words written result = some placed →
        placed.2.regions = written.regions := by
  intro words written result placed h
  unfold placeResult at h
  split at h
  · cases h
    rfl
  · cases h
    rfl
  · cases h
    simp
  · cases h

/-- The parsed arguments and Core result of a successful canonical call. This is data. -/
private structure CanonicalCallData where
  /-- the callee's signature -/
  sig : Core.Sig
  /-- the calling convention for `sig` -/
  conv : Convention
  /-- the decoded Core argument values -/
  vals : List Core.Val
  /-- the Core call result -/
  result : Core.CallResult

/-- What a call of the canonical environment gives is the outcome of a Core result of a
represented call whose world extends the call's. -/
private theorem canonicalCalls_some {width : Core.Width} {core : Core.Env}
    {sigs : String → Option Core.Sig} :
    ∀ {sym : String} {world : World} {args : List (BitVec width.bits)} {mem : Memory}
      {outcome : CallOutcome width.bits},
      canonicalCalls width core sigs sym world args mem = some outcome →
        ∃ data : CanonicalCallData,
          world <+: data.result.world ∧
            canonicalOutcome width data.sig data.conv (args.map BitVec.toNat) mem
                (callView width data.sig data.conv data.vals (args.map BitVec.toNat) mem).spans
                data.result =
              some outcome := by
  intro sym world args mem outcome call
  simp only [canonicalCalls, bind, Option.bind_eq_some_iff, Except.toOption] at call
  obtain ⟨sig, -, rest⟩ := call
  obtain ⟨conv, -, rest⟩ := rest
  obtain ⟨vals, -, rest⟩ := rest
  split at rest
  · cases rest
  · simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨result, -, rest⟩ := rest
    split at rest
    · cases rest
    · rename_i extending
      refine ⟨⟨sig, conv, vals, result⟩, ?_, rest⟩
      simpa [List.isPrefixOf_iff_prefix] using extending

/-- The outcome a Core result determines has the result's world and the regions of the memory
the call starts from. -/
theorem canonicalOutcome_facts {width : Core.Width} {sig : Core.Sig} {conv : Convention} :
    ∀ {words : List Nat} {mem : Memory} {spans : List Span} {result : Core.CallResult}
      {outcome : CallOutcome width.bits},
      canonicalOutcome width sig conv words mem spans result = some outcome →
        outcome.world = result.world ∧ outcome.mem.regions = mem.regions := by
  intro words mem spans result outcome h
  simp only [canonicalOutcome, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨written, writtenOk, rest⟩ := h
  obtain ⟨placed, placedOk, rfl⟩ := rest
  exact ⟨rfl, (placeResult_regions placedOk).trans (writeFinals_regions writtenOk)⟩

/-- A call of the canonical environment keeps the regions of the memory it starts from. -/
public theorem canonicalCalls_keepsRegions {width : Core.Width} {core : Core.Env}
    {sigs : String → Option Core.Sig} :
    ∀ {sym : String} {world : World} {args : List (BitVec width.bits)} {mem : Memory}
      {outcome : CallOutcome width.bits},
      canonicalCalls width core sigs sym world args mem = some outcome →
        outcome.mem.regions = mem.regions := by
  intro sym world args mem outcome call
  obtain ⟨data, -, h⟩ := canonicalCalls_some call
  exact (canonicalOutcome_facts h).2

/-- A call of the canonical environment extends the world it starts from. -/
public theorem canonicalCalls_appends {width : Core.Width} {core : Core.Env}
    {sigs : String → Option Core.Sig} :
    ∀ {sym : String} {world : World} {args : List (BitVec width.bits)} {mem : Memory}
      {outcome : CallOutcome width.bits},
      canonicalCalls width core sigs sym world args mem = some outcome →
        world <+: outcome.world := by
  intro sym world args mem outcome call
  obtain ⟨data, extending, h⟩ := canonicalCalls_some call
  rw [(canonicalOutcome_facts h).1]
  exact extending

/-! ## Reading back what a call represents -/

/-- The bytes of a number read back as bytes are the bytes. -/
theorem natToBytes_bytesToNat :
    ∀ bytes : List UInt8, natToBytes (Core.Layout.bytesToNat bytes) bytes.length = bytes
  | [] => rfl
  | byte :: rest => by
    have small := byte.toNat_lt
    simp only [natToBytes, Core.Layout.bytesToNat, List.length_cons]
    congr 1
    · apply UInt8.toNat_inj.mp
      simp
    · have :
        (byte.toNat + 256 * Core.Layout.bytesToNat rest) / 256 = Core.Layout.bytesToNat rest := by
        omega
      rw [this]
      exact natToBytes_bytesToNat rest

/-- The bytes of a number depend only on the number modulo the bytes' range. -/
theorem natToBytes_mod :
    ∀ (count value : Nat), natToBytes (value % 2 ^ (8 * count)) count = natToBytes value count
  | 0, _ => rfl
  | count + 1, value => by
    simp only [natToBytes]
    congr 1
    · apply UInt8.toNat_inj.mp
      have split : 2 ^ (8 * (count + 1)) = 256 * 2 ^ (8 * count) := by
        rw [Nat.mul_succ, Nat.pow_add]
        omega
      simp [split, Nat.mod_mul_right_mod]
    · have split : 2 ^ (8 * (count + 1)) = 256 * 2 ^ (8 * count) := by
        rw [Nat.mul_succ, Nat.pow_add]
        omega
      rw [split, Nat.mod_mul_right_div_self]
      exact natToBytes_mod count (value / 256)

/-- The words of a parameter that represent a Core value read back as that value. Reading back
takes the type's size, which the layout's round trip shows is the length of its encoding, and a
word class must give that size, as `Convention.ofSig` gives it. -/
theorem decodeParam_of_represents {width : Core.Width} {mem : Memory} {cls : ParamClass}
    {ty : Core.Ty} :
    ∀ {value : Core.Val} {words : List Nat},
      (∀ bytes, cls = .word bytes → bytes = ty.size width) →
        (paramView width mem cls ty value words).represents = true →
        decodeParam width mem cls ty words = some value := by
  intro value words classSize represents
  unfold paramView at represents
  split at represents
  · simp only [beq_iff_eq] at represents
    simp [decodeParam, represents]
  · rename_i size word
    split at represents
    · rename_i bytes encoded
      simp only [beq_iff_eq] at represents
      obtain ⟨length, decoded⟩ := Core.Layout.roundTrip width ty value bytes encoded
      have sized : size = ty.size width := classSize size rfl
      simp only [decodeParam, sized, ite_true]
      rw [← natToBytes_mod, ← sized, represents, sized, ← length, natToBytes_bytesToNat, decoded]
    · cases represents
  · -- a scalar of two words: the words' low bytes are the encoding's two halves
    rename_i low high
    split at represents
    · rename_i bytes encoded
      simp only [Bool.and_eq_true, beq_iff_eq] at represents
      obtain ⟨⟨length, lowIs⟩, highIs⟩ := represents
      obtain ⟨-, decoded⟩ := Core.Layout.roundTrip width ty value bytes encoded
      have lowBytes := natToBytes_bytesToNat (bytes.take width.bytes)
      have highBytes := natToBytes_bytesToNat (bytes.drop width.bytes)
      simp only [List.length_take, List.length_drop, length,
        show min width.bytes (2 * width.bytes) = width.bytes by omega,
        show 2 * width.bytes - width.bytes = width.bytes by omega] at lowBytes highBytes
      rw [decodeParam, ← natToBytes_mod, lowIs, lowBytes, ← natToBytes_mod, highIs, highBytes,
        List.take_append_drop, decoded]
    · cases represents
  · rename_i exclusive target addr
    split at represents
    · rename_i bytes encoded
      obtain ⟨length, decoded⟩ := Core.Layout.roundTrip width target value bytes encoded
      simp only [Lower.holdsBytes, Bool.and_eq_true, beq_iff_eq] at represents
      simp only [decodeParam, ← length, represents.1.1, decoded]
    · cases represents
  · rename_i exclusive elem addr len
    split at represents
    · rename_i elems
      split at represents
      · rename_i bytes encoded
        obtain ⟨length, decoded⟩ := Core.Layout.roundTrip width _ _ bytes encoded
        simp only [Lower.holdsBytes, Bool.and_eq_true, beq_iff_eq] at represents
        have sameLength : elems.length = len := represents.1.1.symm
        have held : mem.readBytes addr bytes.length = bytes := represents.1.2.1
        subst sameLength
        simp only [decodeParam, ← length, held, decoded]
      · cases represents
    · cases represents
  · cases represents

/-- The words of a call that represent Core arguments read back as those arguments, when every
word class gives its parameter type's size. -/
public theorem decodeArgs_of_represents {width : Core.Width} {mem : Memory} :
    ∀ {classes : List ParamClass} {tys : List Core.Ty} {vals : List Core.Val} {words : List Nat},
      (∀ bytes ty, (ParamClass.word bytes, ty) ∈ classes.zip tys → bytes = ty.size width) →
        (argsView width mem classes tys vals words).represents = true →
        decodeArgs width mem classes tys words = some vals
  | [], [], [], [], _, _ => rfl
  | [], [], [], _ :: _, _, represents => by simp [argsView] at represents
  | cls :: classes, ty :: tys, value :: vals, words, sizes, represents => by
    simp only [argsView, Bool.and_eq_true] at represents
    have here :=
      decodeParam_of_represents (fun bytes same => sizes bytes ty (by simp [same])) represents.1
    have rest :=
      decodeArgs_of_represents
        (fun bytes ty member => sizes bytes ty (List.mem_cons_of_mem _ member)) represents.2
    simp [decodeArgs, here, rest]
  | [], _ :: _, _, _, _, represents => by simp [argsView] at represents
  | [], [], _ :: _, _, _, represents => by simp [argsView] at represents
  | _ :: _, [], _, _, _, represents => by simp [argsView] at represents
  | _ :: _, _ :: _, [], _, _, represents => by simp [argsView] at represents

end Millipede.Link
