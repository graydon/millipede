module

public import Millipede.Compile.Abi
public import Millipede.Compile.Syscall

/-!
# The buffers of a call of C

What a call of a C function reads and writes and records in its event, computed from its Core
signature and word convention alone, so that a machine model of the call and Core's meaning of it,
`Millipede.Core.Ctx.callExtern`, agree by construction.

Each reference and slice argument names a buffer that the call reads, its target or its elements,
and the call also writes the buffers of the exclusive ones, in parameter order, and last a hidden
result buffer. The event records every argument word except these addresses, and of a word that
holds a narrower value only the value's bytes, because a C callee ignores the bytes above them.

`CEntry` is a C function's entry as the loader marks it, and `cCallMeaning` what a machine's call of
the entry does, the same for every target: the call reads its input buffers, the oracle answers one
extern call, the answer's bytes fill the buffers the call writes, and the result words are the
oracle's. What differs between targets is only which registers hold the arguments and the results,
which each machine's step takes care of.
-/

namespace Millipede.Lower

open Millipede.Core

/-- The number of low bytes of each argument word that a call's event records, for parameters
of the given classes, in order. An address records a whole word, though the event drops it. -/
@[expose]
public def Convention.paramBytes (width : Width) (classes : List ParamClass) : List Nat :=
  classes.flatMap fun cls =>
    match cls with
    | .none => []
    | .word bytes => [bytes]
    | .ref => [width.bytes]
    | .slice | .wide => [width.bytes, width.bytes]

/-- The number of low bytes of each argument word that a call's event records, in order. -/
@[expose]
public def Convention.argBytes (width : Width) (conv : Convention) : List Nat :=
  (match conv.result with
    | .hidden _ => [width.bytes]
    | _ => []) ++
    Convention.paramBytes width conv.params

/-- The buffers the parameters of types `tys` and classes `classes` pass, when their first
argument word has index `index` among the argument words `words`. -/
@[expose]
public def paramBuffers (width : Width) (words : List Nat) :
    (index : Nat) → List ParamClass → List Ty → SyscallBuffers
  | index, cls :: classes, ty :: tys =>
    let later := paramBuffers width words (index + cls.wordCount) classes tys
    let withBuffer (buf : Buffer) (exclusive : Bool) : SyscallBuffers :=
      { later with
        inputs := buf :: later.inputs,
        outputs := if exclusive then buf :: later.outputs else later.outputs }
    match cls, ty with
    | .ref, .ref exclusive target => withBuffer ⟨index, target.size width⟩ exclusive
    | .slice, .slice exclusive elem =>
      withBuffer ⟨index, words.getD (index + 1) 0 * elem.size width⟩ exclusive
    | _, _ => later
  | _, _, _ => { inputs := [], output := none }

/-- The buffers a call of a C function with signature `sig` and convention `conv` reads and
writes when its argument words are `words`. -/
@[expose]
public def cBuffers (width : Width) (sig : Sig) (conv : Convention) (words : List Nat) :
    SyscallBuffers :=
  match conv.result with
  | .hidden bytes =>
    let params := paramBuffers width words 1 conv.params sig.params
    { params with outputs := params.outputs ++ [⟨0, bytes⟩] }
  | _ => paramBuffers width words 0 conv.params sig.params

end Millipede.Lower

/-! ## The machine's call of C -/

namespace Millipede

/-- The entry of a C function as the loader marks it, on every target: its address, symbol, number
of argument words, the buffers a call with given arguments reads and writes, and how its result returns. This
is data, which `CEntry.ofSig` computes from the function's Core signature. -/
public structure CEntry where
  /-- the address of the function's entry -/
  addr : Nat
  /-- the function's symbol -/
  symbol : String
  /-- the number of argument words; the first are in the argument registers and the rest on the
  stack, in words from the stack pointer up -/
  arity : Nat
  /-- the buffers a call with these argument words reads and writes, from its contract -/
  buffers : List Nat → SyscallBuffers
  /-- the number of result words, one or two, in the first result registers -/
  resultWords : Nat := 1
  /-- the number of low bytes of each argument word that the event records; a word past the end
  of the list is recorded whole -/
  argBytes : List Nat := []
  /-- whether the result goes through a hidden pointer, the first argument word, which the
  function returns in the first result register. The System V convention of x86-64 returns it in
  `rax`; the targets whose convention does not return it take no such entry. -/
  hiddenResult : Bool := false

/-- The entry at `addr` of the C function `symbol` with Core signature `sig` under the C
convention at word width `width`, or the refusal of a signature that cannot cross a call. -/
@[expose]
public def CEntry.ofSig (addr : Nat) (symbol : String) (sig : Core.Sig)
    (width : Core.Width := .w64) : Except String CEntry := do
  let conv ← Lower.Convention.ofSig width sig
  return { addr, symbol, arity := conv.argWords, buffers := Lower.cBuffers width sig conv,
           resultWords := conv.resultWords, argBytes := conv.argBytes width,
           hiddenResult := conv.result.isHidden }

/-- The entry of a C function passes a hidden result pointer exactly when its signature's
convention does. -/
public theorem CEntry.ofSig_hiddenResult {addr : Nat} {symbol : String} {sig : Core.Sig}
    {entry : CEntry} {width : Core.Width} (made : CEntry.ofSig addr symbol sig width = .ok entry) :
    entry.hiddenResult = Lower.Convention.hiddenOf width sig := by
  simp only [CEntry.ofSig, bind, Except.bind, pure, Except.pure] at made
  unfold Lower.Convention.hiddenOf
  split at made
  · cases made
  · rename_i conv ofSig
    cases made
    simp [ofSig]

/-- The argument words with each reduced to its low bytes, as many as `argBytes` gives for it. -/
@[expose]
public def maskWords : List Nat → List Nat → List Nat
  | bytes :: rest, word :: words => word % 2 ^ (8 * bytes) :: maskWords rest words
  | [], words => words
  | _ :: _, [] => []

/-- The memory after the answer's bytes `out` are written over the buffers `bufs` in order, each
taking at most its length, as a machine's call of C writes the memory. -/
@[expose]
public def Memory.writeBuffers (mem : Memory) (args : List Nat) : List Buffer → List UInt8 → Memory
  | [], _ => mem
  | buf :: bufs, out =>
    (mem.writeBytes (buf.addr args) (out.take buf.len)).writeBuffers args bufs (out.drop buf.len)

/-- The result words a call of the C function `entry` leaves in the result registers, as a
machine's call of C sets them from the oracle's result: the hidden pointer, or the result's low word and, for a
result of two words, its high word. -/
@[expose]
public def cResults (entry : CEntry) (argWords : List Nat) (result : Nat) (wordBits : Nat := 64) :
    List (BitVec wordBits) :=
  if entry.hiddenResult then [BitVec.ofNat wordBits (argWords.headD 0)].take entry.resultWords
  else
    if entry.resultWords = 2 then
      [BitVec.ofNat wordBits result, BitVec.ofNat wordBits (result / 2 ^ wordBits)]
    else [BitVec.ofNat wordBits result].take entry.resultWords

/-- What a call of the C function `entry` with the argument words `args` does to the memory
`mem` and the world, as a machine's call of C does it, read on Lin's memory: the call reads its
input buffers, the oracle answers one extern call, the answer's bytes fill the buffers the call
writes, and the result words are what the call leaves in the result registers, each holding the
oracle's whole result. The call is stuck when the number of words is not the entry's or a buffer is not
accessible. -/
@[expose]
public def cCallMeaning {wordBits : Nat} (oracle : Oracle) (entry : CEntry) (world : World)
    (args : List (BitVec wordBits)) (mem : Memory) : Option (CallOutcome wordBits) :=
  let argWords : List Nat := args.map (·.toNat)
  let buffers : SyscallBuffers := entry.buffers argWords
  if args.length = entry.arity ∧ buffers.accessible argWords mem = true then
    let bytesIn : List UInt8 :=
      buffers.inputs.flatMap fun buf => mem.readBytes (buf.addr argWords) buf.len
    let outcome : ExternOutcome :=
      World.callExtern oracle world
        { name := .cfn entry.symbol,
          args := keepWords buffers.addrArgs 0 (maskWords entry.argBytes argWords), bytesIn }
    some
      { results := cResults entry argWords outcome.answer.result wordBits,
        mem := mem.writeBuffers argWords buffers.writes outcome.answer.bytesOut,
        world := outcome.world }
  else none

/-- The memory after the answer's bytes are written over buffers keeps its regions. -/
public theorem Memory.writeBuffers_regions (args : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      (mem.writeBuffers args bufs out).regions = mem.regions
  | [], _, _ => rfl
  | _ :: bufs, _, _ => (Memory.writeBuffers_regions args bufs _ _).trans rfl

/-- The oracle, C entry, world, argument words, and memory for one call of a C function. This is
data. -/
public structure CCallInput (wordBits : Nat) where
  /-- the oracle answering extern calls -/
  oracle : Oracle
  /-- the C function entry being called -/
  entry : CEntry
  /-- the world before the call -/
  world : World
  /-- the argument words passed to the C function -/
  args : List (BitVec wordBits)
  /-- the memory before the call -/
  mem : Memory

/-- A call of a C function appends one event to the world and keeps the memory's regions. -/
public theorem cCallMeaning_outcome {wordBits : Nat} (call : CCallInput wordBits)
    {outcome : CallOutcome wordBits}
    (called : cCallMeaning call.oracle call.entry call.world call.args call.mem = some outcome) :
    call.world <+: outcome.world ∧ outcome.mem.regions = call.mem.regions := by
  unfold cCallMeaning at called
  simp only at called
  split at called
  · simp only [Option.some.injEq] at called
    subst called
    exact ⟨⟨_, rfl⟩, Memory.writeBuffers_regions (call.args.map (·.toNat)) _ _ call.mem⟩
  · cases called

/-- The one event a call of a C function appends is a call of that function. -/
public theorem cCallMeaning_event {wordBits : Nat} (call : CCallInput wordBits)
    {outcome : CallOutcome wordBits}
    (called : cCallMeaning call.oracle call.entry call.world call.args call.mem = some outcome) :
    ∃ event : Event,
      outcome.world = call.world ++ [event] ∧ event.call.name = .cfn call.entry.symbol := by
  unfold cCallMeaning at called
  simp only at called
  split at called
  · simp only [Option.some.injEq] at called
    subst called
    exact ⟨_, rfl, rfl⟩
  · cases called

/-- A `mapM` into `Option` gives a list exactly when it gives each element's image at its index. -/
public theorem mapM_some_iff {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β},
      xs.mapM f = some ys ↔
        xs.length = ys.length ∧ ∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = some ys[i]
  | [], ys => by cases ys <;> simp [eq_comm]
  | x :: xs, ys => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, mapM_some_iff]
    constructor
    · rintro ⟨y, hy, ys, ⟨len, each⟩, rfl⟩
      refine ⟨by simp [len], fun i h h' => ?_⟩
      cases i <;>
        first
        | exact hy
        |
          exact
            each _
              (by
                simp at h
                omega)
              (by
                simp at h'
                omega)
    · rintro ⟨len, each⟩
      cases ys with
      | nil => simp at len
      | cons y ys =>
        exact
          ⟨y, each 0 (by simp) (by simp), ys,
            ⟨by simpa using len, fun i h h' =>
              each (i + 1)
                (by
                  simp
                  omega)
                (by
                  simp
                  omega)⟩,
            rfl⟩

/-- A call of a C function that produces an outcome has as many argument words as the entry says
and accessible buffers. -/
public theorem cCallMeaning_arity {wordBits : Nat} (call : CCallInput wordBits)
    {outcome : CallOutcome wordBits}
    (called : cCallMeaning call.oracle call.entry call.world call.args call.mem = some outcome) :
    call.args.length = call.entry.arity ∧
      (call.entry.buffers (call.args.map (·.toNat))).accessible (call.args.map (·.toNat)) call.mem =
        true := by
  unfold cCallMeaning at called
  simp only at called
  split at called
  · assumption
  · cases called

/-- Every buffer a call writes may be written when its buffers are accessible. -/
public theorem SyscallBuffers.writes_writable {buffers : SyscallBuffers} {args : List Nat}
    {mem : Memory} (haccess : buffers.accessible args mem = true) :
    ∀ buf ∈ buffers.writes, mem.writable (buf.addr args) buf.len = true := by
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at haccess
  exact haccess.2

/-- Writing the answer of a call of C keeps the regions and every byte outside its buffers, and
writes a byte alike on two memories that hold it alike. -/
public theorem writeBuffers_bytes (args : List Nat) (a : Nat) (bufs : List Buffer) :
    ∀ (mem mem' : Memory) (out : List UInt8),
      (mem.writeBuffers args bufs out).regions = mem.regions ∧
        ((∀ buf ∈ bufs, ¬(buf.addr args ≤ a ∧ a < buf.addr args + buf.len)) →
          (mem.writeBuffers args bufs out).bytes a = mem.bytes a) ∧
        (mem.bytes a = mem'.bytes a →
          (mem.writeBuffers args bufs out).bytes a =
            (mem'.writeBuffers args bufs out).bytes a) := by
  induction bufs with
  | nil => simp [Memory.writeBuffers]
  | cons buf bufs ih =>
    intro mem mem' out
    obtain ⟨regions, outside, congr⟩ :=
      ih (mem.writeBytes (buf.addr args) (out.take buf.len))
        (mem'.writeBytes (buf.addr args) (out.take buf.len)) (out.drop buf.len)
    simp only [Memory.writeBuffers, List.mem_cons, forall_eq_or_imp]
    refine ⟨regions, fun ⟨here, rest⟩ => (outside rest).trans ?_, fun same => congr ?_⟩ <;>
      simp only [Memory.writeBytes, List.length_take] <;>
      split <;>
      first
      | rfl
      | omega
      | exact same

end Millipede
