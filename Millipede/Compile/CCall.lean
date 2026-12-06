module

public import Millipede.Compile.Abi
public import Millipede.Compile.Syscall

/-!
# The buffers of a call of C

What a call of a C function reads and writes in memory and records in its event, computed from
the function's Core signature and its word convention alone, so that a machine model of the call
and Core's meaning of it agree by construction. The rule is Core's, which
`Millipede.Core.Ctx.callExtern` gives in Core's terms.

The address word of each reference and slice names a buffer that the call reads. A reference's
buffer holds its target, and a slice's holds its elements, whose number is the slice's length
word. The call also writes the buffer of each exclusive reference and slice, in parameter order,
and last the buffer of a result that goes through a hidden pointer. The event records every
argument word except these addresses and the hidden pointer, and of a word that holds a value
narrower than a word it records only the value's bytes, because a C callee ignores the bytes above
them.
-/

@[expose] public section

namespace Millipede.Lower

open Millipede.Core

/-- The number of low bytes of each argument word that a call's event records, in order. An
address records a whole word, though the event drops it. -/
def Convention.argBytes (width : Width) (conv : Convention) : List Nat :=
  (match conv.result with | .hidden _ => [width.bytes] | _ => []) ++
    conv.params.flatMap fun cls =>
      match cls with
      | .none => []
      | .word bytes => [bytes]
      | .ref => [width.bytes]
      | .slice => [width.bytes, width.bytes]

/-- The buffers the parameters of types `tys` and classes `classes` pass, when their first
argument word has index `index` among the argument words `words`. -/
def paramBuffers (width : Width) (words : List Nat) :
    (index : Nat) → List ParamClass → List Ty → SyscallBuffers
  | index, cls :: classes, ty :: tys =>
    let later := paramBuffers width words (index + cls.wordCount) classes tys
    let withBuffer (buf : Buffer) (exclusive : Bool) : SyscallBuffers :=
      { later with inputs := buf :: later.inputs,
                   outputs := if exclusive then buf :: later.outputs else later.outputs }
    match cls, ty with
    | .ref, .ref exclusive target => withBuffer ⟨index, target.size width⟩ exclusive
    | .slice, .slice exclusive elem =>
      withBuffer ⟨index, words.getD (index + 1) 0 * elem.size width⟩ exclusive
    | _, _ => later
  | _, _, _ => { inputs := [], output := none }

/-- The buffers a call of a C function with signature `sig` and convention `conv` reads and
writes when its argument words are `words`. -/
def cBuffers (width : Width) (sig : Sig) (conv : Convention) (words : List Nat) :
    SyscallBuffers :=
  match conv.result with
  | .hidden bytes =>
    let params := paramBuffers width words 1 conv.params sig.params
    { params with outputs := params.outputs ++ [⟨0, bytes⟩] }
  | _ => paramBuffers width words 0 conv.params sig.params

end Millipede.Lower
