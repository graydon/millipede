module

public import Millipede.Compile.Lower
public import Millipede.Compile.BorrowSoundCall
public import Millipede.Compile.FlatSem
public import Millipede.Core.CostSized

/-!
# The correctness of lower

`Lower.Statement` says that `lower` keeps the meaning of every function it accepts. It is a
forward simulation stated at the boundary of a call, which is where Core and Flat meet: when
argument words and memory represent Core argument values under the function's word convention,
and the Core function gives back a result, the lowered function returns words and memory that
represent that result and the final values of its exclusive references and slices, with the same
events. It holds for every placement of the function's data block that the stack oracle may give,
and for every environment whose Flat functions realise the Core functions they stand for, so a
caller's proof never unfolds a callee.

A value is represented in memory by its encoding, `Core.Ty.encode`, with padding zero. A scalar
argument word is its number, a reference is the address of its target's encoding and a slice is
the address of the encoding of its elements and their number. An aggregate of at most one word is
the little-endian number of its bytes, and only those bytes of an argument word count, because a
C caller leaves the bytes above a narrow argument unspecified. A result of at most two words is
its bytes read as one or two such numbers, zero above the bytes, which is how a lowered function
returns it, while a C function's result counts only by its bytes, which `RealisesC` says. A wider
result is written through the hidden pointer, the first argument word. The memory a reference, a
slice or the hidden pointer passes ends below `2 ^ bits`, as every address of the machine does, so
the code's address arithmetic never wraps.

What a call may change is fixed too. A function's data block is a region of memory that exists from
its entry to its return, placed by the stack oracle in the free stack, a set of addresses that no
region of the caller's memory covers. Outside the free stack a callee writes only the targets of its
exclusive references and slices and its hidden result buffer, and it leaves the regions as they
were, so what it leaves there is determined by its result and final values. `Realises` packs these
conditions for one Core meaning and one Flat meaning, and `Lower.Statement` says that a lowered
function realises its Core function whenever its callees realise theirs.

The predicates that read only finite data are `Bool` functions, so they are checked on compiled
examples by evaluation, as `Tests/FrontLowerCorrect.lean` does for `kindOf` and `twice`.
-/

namespace Millipede.Lower

open Millipede.Core

/-- A run of bytes in memory and whether the callee may write it. This is data. -/
public structure Span where
  /-- the first address -/
  addr : Nat
  /-- the number of bytes -/
  len : Nat
  /-- whether the callee may write the bytes -/
  exclusive : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Whether an address lies in a span. -/
@[expose]
public def Span.contains (span : Span) (a : Nat) : Bool :=
  span.addr ≤ a && a < span.addr + span.len

/-- Whether two spans share no address. -/
@[expose]
public def Span.disjoint (s t : Span) : Bool :=
  s.len == 0 || t.len == 0 || s.addr + s.len ≤ t.addr || t.addr + t.len ≤ s.addr

/-- Whether memory holds `bytes` at `addr` and they may be accessed as a span says. -/
@[expose]
public def holdsBytes (mem : Memory) (addr : Nat) (bytes : List UInt8) (exclusive : Bool) : Bool :=
  mem.readBytes addr bytes.length == bytes &&
    (if exclusive then mem.writable addr bytes.length else mem.readable addr bytes.length)

/-- What one parameter's words show of the memory a call passes: the span of its target for a
reference or slice. This is data. -/
public structure ParamView where
  /-- whether the words and memory represent the parameter's value -/
  represents : Bool
  /-- the span the parameter passes, if it is a reference or a slice -/
  span : Option Span

/-- How the words `words` of one parameter of type `ty` and class `cls` represent the Core
value `v` passed for it, in memory `mem`. A word represents a value when its low bytes hold the
value's encoding, and the two words of a scalar wider than a word hold the low word's bytes and then
the rest. -/
@[expose]
public def paramView (width : Width) (mem : Memory) (cls : ParamClass) (ty : Ty) (v : Val)
    (words : List Nat) : ParamView :=
  match cls, ty, words with
  | .none, _, [] => ⟨v == .unit, none⟩
  | .word size, _, [w] =>
    match ty.encode width v with
    | some bytes => ⟨w % 2 ^ (8 * size) == Layout.bytesToNat bytes, none⟩
    | none => ⟨false, none⟩
  | .wide, _, [low, high] =>
    match ty.encode width v with
    | some bytes =>
      ⟨bytes.length == 2 * width.bytes &&
          low % 2 ^ (8 * width.bytes) == Layout.bytesToNat (bytes.take width.bytes) &&
          high % 2 ^ (8 * width.bytes) == Layout.bytesToNat (bytes.drop width.bytes),
        none⟩
    | none => ⟨false, none⟩
  | .ref, .ref exclusive target, [addr] =>
    match target.encode width v with
    | some bytes =>
      ⟨holdsBytes mem addr bytes exclusive && decide (addr + bytes.length ≤ 2 ^ width.bits),
        some ⟨addr, bytes.length, exclusive⟩⟩
    | none => ⟨false, none⟩
  | .slice, .slice exclusive elem, [addr, len] =>
    match v with
    | .agg elems =>
      match (Ty.arr elem elems.length).encode width v with
      | some bytes =>
        ⟨len == elems.length && holdsBytes mem addr bytes exclusive &&
            decide (addr + bytes.length ≤ 2 ^ width.bits),
          some ⟨addr, bytes.length, exclusive⟩⟩
      | none => ⟨false, none⟩
    | _ => ⟨false, none⟩
  | _, _, _ => ⟨false, none⟩

/-- What the argument words of a call show: whether they represent the Core arguments, and the
spans the reference and slice parameters pass, in parameter order. This is data. -/
public structure ArgsView where
  /-- whether the words and memory represent the arguments -/
  represents : Bool
  /-- the spans of the reference and slice parameters, in parameter order -/
  spans : List Span

/-- How the words `words` represent the Core arguments `vals` of parameters of types `tys` and
classes `classes`, in memory `mem`. -/
@[expose]
public def argsView (width : Width) (mem : Memory) :
    List ParamClass → List Ty → List Val → List Nat → ArgsView
  | [], [], [], [] => ⟨true, []⟩
  | cls :: classes, ty :: tys, v :: vals, words =>
    let here := paramView width mem cls ty v (words.take cls.wordCount)
    let rest := argsView width mem classes tys vals (words.drop cls.wordCount)
    ⟨here.represents && rest.represents, here.span.toList ++ rest.spans⟩
  | _, _, _, _ => ⟨false, []⟩

/-- Whether every exclusive span shares no address with any other span of a list. -/
@[expose]
public def exclusiveApart (spans : List Span) : Bool :=
  (List.range spans.length).all fun i =>
    (List.range spans.length).all fun j =>
      i == j || !(spans.getD i default).exclusive && !(spans.getD j default).exclusive ||
        (spans.getD i default).disjoint (spans.getD j default)

/-- The hidden result buffer of a call with convention `conv` and argument words `words`, if the
result goes through one. -/
@[expose]
public def hiddenSpan (conv : Convention) (words : List Nat) : Option Span :=
  match conv.result, words with
  | .hidden bytes, addr :: _ => some ⟨addr, bytes, true⟩
  | _, _ => none

/-- The words that follow the hidden result pointer, if there is one. -/
@[expose]
public def paramWords (conv : Convention) (words : List Nat) : List Nat :=
  match conv.result with
  | .hidden _ => words.drop 1
  | _ => words

/-- Everything a call's input shows: whether the words represent the arguments, and the spans of
the references, slices and hidden result, in that order. This is data. -/
public structure CallView where
  /-- whether the input represents the arguments and its spans are apart as they must be -/
  represents : Bool
  /-- the spans the call passes -/
  spans : List Span

/-- What a call of a function with signature `sig` and convention `conv` shows when it is made
with the words `words` and memory `mem` for the Core arguments `vals`. -/
@[expose]
public def callView (width : Width) (sig : Sig) (conv : Convention) (vals : List Val)
    (words : List Nat) (mem : Memory) : CallView :=
  let args := argsView width mem conv.params sig.params vals (paramWords conv words)
  let hidden := (hiddenSpan conv words).toList
  let hiddenOk :=
    match hidden with
    | [span] => mem.writable span.addr span.len && decide (span.addr + span.len ≤ 2 ^ width.bits)
    | _ => true
  let spans := args.spans ++ hidden
  ⟨words.length == conv.argWords && args.represents && hiddenOk && exclusiveApart spans, spans⟩

/-- The `count` result words of a value whose encoding is `bytes`: word `k` is the little-endian
number of the bytes from `width.bytes * k`, so the bits above a narrow value are zero. -/
@[expose]
public def resultWords (width : Width) (bytes : List UInt8) (count : Nat) : List Nat :=
  (List.range count).map fun k =>
    Layout.bytesToNat (Layout.window bytes (width.bytes * k) width.bytes)

/-- The result words of a value of type `ty` whose encoding is `bytes` in `count` words:
32-bit scalars are sign-extended across a 64-bit word to satisfy RISC-V's C convention. -/
@[expose]
public def resultWordsFor (width : Width) (ty : Ty) (bytes : List UInt8) (count : Nat) : List Nat :=
  if width.bits = 64 ∧ count = 1 ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32) then
    [Scalar.word width .i32 (Layout.bytesToNat bytes)]
  else resultWords width bytes count

/-- Whether the result words `results` and memory `mem` represent the Core result `v` of type
`ty` under the result class `cls`, where `words` are the call's argument words. The words are
exactly `resultWordsFor` of the encoding, sign-extended for 32-bit scalars and zero above other
narrow values, as a lowered function returns them. A result of class `none` takes no word and is a
value of a type of no bytes, such as `()` or an empty structure. -/
@[expose]
public def resultRepresents (width : Width) (cls : ResultClass) (ty : Ty) (v : Val)
    (words : List Nat) (results : List Nat) (mem : Memory) : Bool :=
  match cls with
  | .none => results.isEmpty && ty.encode width v == some []
  | .words count _ =>
    match ty.encode width v with
    | some bytes => results == resultWordsFor width ty bytes count
    | none => false
  | .hidden _ =>
    match ty.encode width v, words with
    | some bytes, addr :: _ => results == [addr] && mem.readBytes addr bytes.length == bytes
    | _, _ => false

/-- Whether memory holds the final values `finals` of the exclusive references and slices among
the parameters of types `tys`, whose spans are `spans` in parameter order. -/
@[expose]
public def finalsRepresent (width : Width) (mem : Memory) : List Ty → List Span → List Val → Bool
  | [], _, finals => finals.isEmpty
  | ty :: tys, spans, finals =>
    match ty with
    | .ref exclusive target =>
      match spans with
      | span :: spans' =>
        if exclusive then
          match finals with
          | final :: finals' =>
            (match target.encode width final with
              | some bytes => mem.readBytes span.addr bytes.length == bytes
              | none => false) &&
              finalsRepresent width mem tys spans' finals'
          | [] => false
        else finalsRepresent width mem tys spans' finals
      | [] => false
    | .slice exclusive elem =>
      match spans with
      | span :: spans' =>
        if exclusive then
          match finals with
          | final@(.agg elems) :: finals' =>
            (match (Ty.arr elem elems.length).encode width final with
              | some bytes => mem.readBytes span.addr bytes.length == bytes
              | none => false) &&
              finalsRepresent width mem tys spans' finals'
          | _ => false
        else finalsRepresent width mem tys spans' finals
      | [] => false
    | _ => finalsRepresent width mem tys spans finals

/-- A call may change the byte at an address only when it lies in an exclusive span passed to the
call or in the free stack, and it leaves the regions as they were. Every other byte, inside a
region or not, keeps its value, so what a call leaves is determined outside the free stack. -/
@[expose]
public def Untouched (free : Nat → Bool) (spans : List Span) (mem mem' : Memory) : Prop :=
  mem'.regions = mem.regions ∧
    ∀ a,
      free a = false →
        (∀ span ∈ spans, span.exclusive → span.contains a = false) → mem'.bytes a = mem.bytes a

/-- What a call leaves behind represents what the Core call gives back: the same events, result
words and memory that represent the result, memory that holds the final values of the exclusive
references and slices, and no change outside the passed spans and the free stack. -/
public structure Represents (width : Width) (free : Nat → Bool) (sig : Sig) (conv : Convention)
    (words : List Nat) (mem : Memory) (spans : List Span) (r : CallResult)
    (out : CallOutcome width.bits) : Prop where
  /-- the events are the Core call's -/
  world : out.world = r.world
  /-- the result words and memory represent the Core result -/
  result :
    resultRepresents width conv.result sig.result r.result words (out.results.map (·.toNat))
        out.mem =
      true
  /-- memory holds the final values of the exclusive references and slices -/
  finals : finalsRepresent width out.mem sig.params spans r.finals = true
  /-- nothing else changes -/
  untouched : Untouched free spans mem out.mem

/-- A Flat meaning realises a Core meaning for a signature, given the free stack `free`: for
every call whose words fit in a machine word and, with memory, represent the Core arguments, whose
memory has no region that covers the free stack, and whose Core call gives back a result, the Flat
meaning gives back an outcome that represents it. -/
@[expose]
public def Realises (width : Width) (free : Nat → Bool) (sig : Sig) (core : FnMeaning)
    (flat : World → List Nat → Memory → CallOutcome width.bits → Prop) : Prop :=
  ∀ (conv : Convention),
    Convention.ofSig width sig = .ok conv →
      ∀ (vals : List Val) (world : World) (r : CallResult) (words : List Nat) (mem : Memory),
        (∀ w ∈ words, w < 2 ^ width.bits) →
          (callView width sig conv vals words mem).represents = true →
          (∀ a, free a = true → (mem.regions.any fun region => region.contains a) = false) →
          core vals world = some r →
          ∃ out,
            flat world words mem out ∧
              Represents width free sig conv words mem
                (callView width sig conv vals words mem).spans r out

/-- A Flat meaning that may depend on the Core arguments realises a Core meaning, as `Realises`
says with the Flat meaning at the arguments of each call. -/
@[expose]
public def RealisesAt (width : Width) (free : Nat → Bool) (sig : Sig) (core : FnMeaning)
    (flat : List Val → World → List Nat → Memory → CallOutcome width.bits → Prop) : Prop :=
  ∀ (conv : Convention),
    Convention.ofSig width sig = .ok conv →
      ∀ (vals : List Val) (world : World) (r : CallResult) (words : List Nat) (mem : Memory),
        (∀ w ∈ words, w < 2 ^ width.bits) →
          (callView width sig conv vals words mem).represents = true →
          (∀ a, free a = true → (mem.regions.any fun region => region.contains a) = false) →
          core vals world = some r →
          ∃ out,
            flat vals world words mem out ∧
              Represents width free sig conv words mem
                (callView width sig conv vals words mem).spans r out

/-- The result words of a call of a function with signature `sig` as a caller of a C function
reads them: word `k` cut to the bytes of the result it carries, because C leaves the bytes above
a narrow result unspecified. -/
@[expose]
public def cutResults {bits : Nat} (width : Width) (sig : Sig) (results : List (Word bits)) :
    List (Word bits) :=
  results.mapIdx fun k word =>
    let low := word.toNat % 2 ^ (8 * min width.bytes (sig.result.size width - width.bytes * k))
    BitVec.ofNat bits
      (if bits = 64 ∧ k = 0 ∧ (sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) then
        Scalar.word .w64 .i32 low
      else low)

/-- A C function's Flat meaning realises a Core meaning for a signature: it does as `Realises`
says once its result words are cut to the bytes of the result, which is all a caller reads of
them. -/
@[expose]
public def RealisesC (width : Width) (free : Nat → Bool) (sig : Sig) (core : FnMeaning)
    (flat : World → List Nat → Memory → CallOutcome width.bits → Prop) : Prop :=
  Realises width free sig core fun world words mem out =>
    ∃ raw, flat world words mem raw ∧ out = { raw with results := cutResults width sig raw.results }

/-- A Flat environment realises a Core environment for the symbols and signatures a module
calls: each callee's Flat meaning realises its Core meaning, with the free stack `free`. -/
@[expose]
public def EnvRealises (width : Width) (free : Nat → Bool) (calls : List (String × Sig))
    (core : Env) (flat : CallEnv width.bits) : Prop :=
  ∀ sym sig,
    (sym, sig) ∈ calls →
      Realises width free sig (core sym) fun world words mem out =>
        flat sym world (words.map (BitVec.ofNat width.bits)) mem = some out

/-- The Flat meaning of a lowered function with its data block at `dataAddr`: some run with
enough fuel returns the outcome, having charged at most `bound` units of cost. -/
@[expose]
public def Runs (width : Width) (ctx : Flat.Ctx width.bits) (flatFn : Flat.Fn)
    (dataAddr bound : Nat) (world : World) (words : List Nat) (mem : Memory)
    (out : CallOutcome width.bits) : Prop :=
  ∃ fuel cost,
    flatFn.run ctx fuel dataAddr world (words.map (BitVec.ofNat width.bits)) mem =
        .returned ⟨out, cost⟩ ∧
      cost ≤ bound

/-- The system calls a term makes, with their numbers and signatures. -/
@[expose]
public def syscallSites : Exp → List (Nat × Sig)
  | .call (.syscall number) sig _ => [(number, sig)]
  | .letIn _ a b | .seq a b | .ite _ a b => syscallSites a ++ syscallSites b
  | .assign _ rhs => syscallSites rhs
  | .loop _ _ _ _ body => syscallSites body
  | .matchEnum _ arms => armSites arms
  | .switch _ _ arms dflt => armSites arms ++ syscallSites dflt
  | _ => []
where
  /-- The system calls the arms of a `match` make. -/
  armSites : ExpList → List (Nat × Sig)
    | .nil => []
    | .cons arm rest => syscallSites arm ++ armSites rest

/-- The target's model of a system call agrees with Core's view of it: for every argument words
the lowered call passes, the input buffers are the shared byte slices in order, at their address
and length words, the output buffer is the only exclusive byte slice, if there is one, and the
call writes no other buffer. This is a fact about the trusted system-call model, checked per
system call the function makes. -/
@[expose]
public def SyscallAgrees (width : Width) (spec : SyscallSpec) (number : Nat) (sig : Sig) : Prop :=
  ∀ conv,
    Convention.ofSig width sig = .ok conv →
      ∀ words : List Nat,
        words.length = conv.argWords →
          let slots := sliceSlots 0 sig.params conv.params
          let buffers := spec.buffers number words
          buffers.inputs.map (fun b => (b.addrArg, b.len)) =
              (slots.filter (!·.2)).map (fun (k, _) => (k, words.getD (k + 1) 0)) ∧
            buffers.output.toList.map (fun b => (b.addrArg, b.len)) =
              (slots.filter (·.2)).map (fun (k, _) => (k, words.getD (k + 1) 0)) ∧
            buffers.outputs = []

/-- What `Lower.Statement` assumes of one lowered function: where its data block lies and what
its callees and system calls do. This is proof-only evidence. -/
public structure Premises (width : Width) (core : Ctx) (flat : Flat.Ctx width.bits) (f : Fn)
    (flatFn : Flat.Fn) (dataAddr : Nat) (free : Nat → Bool) : Prop where
  /-- the Flat semantics runs on words of the target's width -/
  sameWidth : core.width = width
  /-- the Flat oracle is the Core oracle -/
  sameOracle : flat.oracle = core.oracle
  /-- the data block is aligned, lies in the free stack and ends below `2 ^ bits`, as every
  address of the machine does -/
  placed :
    dataAddr % flatFn.dataAlign = 0 ∧
      (∀ a, dataAddr ≤ a → a < dataAddr + flatFn.dataBytes → free a = true) ∧
      dataAddr + flatFn.dataBytes ≤ 2 ^ width.bits
  /-- the callees realise their Core meanings, with the free stack outside this data block -/
  callees :
    EnvRealises width (fun a => free a && !(dataAddr ≤ a && a < dataAddr + flatFn.dataBytes))
      (callSites f.body) core.env flat.env
  /-- the C functions the function calls realise Core's extern calls of them, which the oracle
  answers, up to the bytes above a narrow result -/
  externs :
    ∀ sym sig,
      (sym, sig) ∈ externSites f.body →
        RealisesC width (fun a => free a && !(dataAddr ≤ a && a < dataAddr + flatFn.dataBytes)) sig
          (fun vals world => core.callExtern (.cfn sym) sig vals world) fun world words mem out =>
          flat.env sym world (words.map (BitVec.ofNat width.bits)) mem = some out
  /-- the target's model of each system call the function makes agrees with Core's -/
  syscalls :
    ∀ number sig, (number, sig) ∈ syscallSites f.body → SyscallAgrees width flat.syscalls number sig
  /-- the function passes the checks, with its callees' signatures as it calls them -/
  checked : Check.fn width (callSites f.body) f = .ok () ∧ Borrow.fn width f = .ok ()
  /-- the functions the body calls give back no reference when passed none, as their
  declarations say; the borrow checker's guarantee rests on it -/
  calleesRefFree :
    ∀ sym ∈ f.body.callees,
      ∀ passed world r,
        (∀ v ∈ passed, Borrow.NoAlias.refFree v = true) →
          core.env sym passed world = some r →
          Borrow.NoAlias.refFree r.result = true ∧ ∀ v ∈ r.finals, Borrow.NoAlias.refFree v = true

/-- The units of cost a run of a lowered function may charge: each node of Core's run charges one
unit and the copy and zero loops of its own code at most `flatFn.work`, and the function's entry
and exit charge at most `flatFn.work` each. This is data. -/
public def tickBound (width : Width) (f : Fn) (flatFn : Flat.Fn) : Nat :=
  (flatFn.work + 1) * (f.body.stepBound width + 2)

/-- The units of cost a run of a lowered function may charge for the arguments `vals`: as
`tickBound`, with the nodes of Core's run bounded also by `Fn.sized` at the sizes of the
arguments. This is data. -/
@[expose]
public def tickBoundAt (width : Width) (f : Fn) (flatFn : Flat.Fn) (vals : List Val) : Nat :=
  (flatFn.work + 1) * (min (f.body.stepBound width) (f.sized.eval (vals.map Val.size)) + 2)

/-- The units of cost at given arguments are at most those of every call. -/
public theorem tickBoundAt_le (width : Width) (f : Fn) (flatFn : Flat.Fn) (vals : List Val) :
    tickBoundAt width f flatFn vals ≤ tickBound width f flatFn :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_left _ _) 2)

/-- The units of cost of `tickBoundAt` as a linear function in the sizes of the arguments, from
`Fn.sized` alone. This is data. -/
public def tickSized (f : Fn) (flatFn : Flat.Fn) : SizeLin :=
  .scale (flatFn.work + 1) (.plus 2 f.sized)

/-- The units of cost at given arguments are at most `tickSized` at their sizes. -/
public theorem tickBoundAt_le_sized (width : Width) (f : Fn) (flatFn : Flat.Fn) (vals : List Val) :
    tickBoundAt width f flatFn vals ≤ (tickSized f flatFn).eval (vals.map Val.size) := by
  simp only [tickBoundAt, tickSized, SizeLin.eval_scale, SizeLin.eval_plus]
  have := Nat.min_le_right (f.body.stepBound width) (f.sized.eval (vals.map Val.size))
  exact Nat.mul_le_mul_left _ (by omega)

/-- `lower` keeps the meaning of every function it accepts: under the premises, for every
placement of its data block, the lowered function realises the Core function, with the free stack
`free`, and a call's run charges at most `tickBoundAt` units of cost at its arguments, because
each node of Core's run is one unit of cost in Flat's and its copy and zero loops a bounded number
more. -/
@[expose]
public def Statement : Prop :=
  ∀ (width : Width) (core : Ctx) (flat : Flat.Ctx width.bits) (f : Fn) (flatFn : Flat.Fn)
    (dataAddr : Nat) (free : Nat → Bool),
    lowerFn width f = .ok flatFn →
      Premises width core flat f flatFn dataAddr free →
      RealisesAt width free f.sig (f.meaning core) fun vals =>
        Runs width flat flatFn dataAddr (tickBoundAt width f flatFn vals)

/-- Arguments that words and memory represent hold no reference, because each has an
encoding. -/
private theorem argsView_refFree {width : Width} {mem : Memory} :
    ∀ {classes : List ParamClass} {tys : List Ty} {vals : List Val} {words : List Nat},
      (argsView width mem classes tys vals words).represents = true →
        ∀ v ∈ vals, Borrow.NoAlias.refFree v = true
  | [], [], [], [], _ | [], [], [], _ :: _, _ => by simp
  | cls :: classes, ty :: tys, v :: vals, words, h => by
    simp only [argsView, Bool.and_eq_true] at h
    refine List.forall_mem_cons.mpr ⟨?_, argsView_refFree h.2⟩
    have here := h.1
    unfold paramView at here
    repeat' split at here
    all_goals
      first
      | ( simp only [beq_iff_eq] at here
          subst here
          rfl)
      | exact Borrow.NoAlias.encode_refFree width _ _ (bytes := _) (by assumption)
      | cases here
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h =>
    by simp [argsView] at h

/-- Inputs to `callView` packed for lemmas about represented calls. This is data. -/
public structure CallViewSite where
  /-- target word width -/
  width : Width
  /-- Core signature of the call -/
  sig : Sig
  /-- ABI convention of the call -/
  conv : Convention
  /-- Core argument values -/
  vals : List Val
  /-- machine argument words -/
  words : List Nat
  /-- entry memory -/
  mem : Memory

/-- The arguments of a call that its words and memory represent hold no reference. -/
public theorem callView_refFree (site : CallViewSite)
    (represents :
      (callView site.width site.sig site.conv site.vals site.words site.mem).represents = true) :
    ∀ v ∈ site.vals, Borrow.NoAlias.refFree v = true := by
  simp only [callView, Bool.and_eq_true] at represents
  exact argsView_refFree represents.1.1.2

end Millipede.Lower
