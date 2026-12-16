module

public import Millipede.Target.X64.Select
public import Millipede.Compile.Syscall
public import Millipede.Tests.SelectSamples
meta import Millipede.Target.X64.Select
meta import Millipede.Compile.Syscall
meta import Millipede.Tests.SelectSamples

/-!
# Tests of instruction selection

The checks below cover what `select_correct` does not: the frame layout of the samples, that the
selector and the assembler accept every sample, and the refusals of the selector, each with the
construct its message names. `scripts/test-select.sh` runs the selected samples natively.
Accepting a parameter in a reserved register in `select` makes the first refusal check fail.
-/

@[expose] public section

namespace Millipede.X64.Tests.Select

open Millipede.Lin (Loc)
open Millipede.Tests.SelectSamples

-- The frames of the samples keep `rsp` 16-byte aligned at calls and the data block aligned.
#guard sampleModule.fns.all fun fn =>
  let frame := Frame.ofFn fn
  frame.stackBytes % 16 == 0 && frame.dataOffset % 16 == 0

-- `mp_add3` saves `rbx` and has a spill slot: the frame is 48 bytes from the return address
-- down.
#guard (Frame.ofFn add3).stackBytes == 48 && (Frame.ofFn add3).savedRegs == [.rbx]

-- `mp_call8` passes two words on the stack.
#guard (Frame.ofFn call8).outArgWords == 2

-- Every sample selects and assembles.
#guard sampleModule.fns.all fun fn => (select fn >>= assemble).toBool

-- The sample module emits an object with one symbol per function and extern, and one
-- relocation per call.
#guard match emitModule sampleModule with
  | .ok obj => obj.symbols.length == 14 && obj.relocs.length == 4
  | .error _ => false

/-- Whether a selection is refused with a message that contains `text`. -/
def refusedWith (result : Except String (List Instr)) (text : String) : Bool :=
  match result with
  | .error message => (message.splitOn text).length > 1
  | .ok _ => false

-- A location in a scratch register is refused.
#guard refusedWith (select { add3 with params := [.reg .r11, .reg .rax, .stack 0] }) "reserved"

-- A spill slot beyond the frame's is refused.
#guard refusedWith (select { add3 with stackSlots := 0 }) "outside the spill slots"

-- Three result words are refused.
#guard refusedWith (select { add3 with results := 3 }) "result words"

-- A caller-saved register live across a call is refused.
#guard refusedWith
  (select { callSaved with code := [.call "f" [] [], .ret [.loc (.reg .rsi)]],
                           params := [.reg .rsi, .reg .r13] })
  "destroys"

-- A location read before it is written, other than a parameter, is refused.
#guard refusedWith (select { add3 with code := [.ret [.loc (.reg .rcx)]] }) "live at entry"

-- A call of an undeclared symbol is refused when the module is emitted.
#guard match emitModule { sampleModule with externs := ["c_sum8"] } with
  | .error message => (message.splitOn "neither defined nor").length > 1
  | .ok _ => false

-- An indexed store of a register word takes one store instruction; an immediate takes `lea` first.
#guard (Sel.selectStoreIdx (Sel.kit.ctxOf add3) .w8 (.loc (.reg .rdi)) (.loc (.reg .rsi)) 3 8
    (.loc (.reg .rax))).toOption ==
  some [.store64 { base := .rdi, disp := 8, index := some (.rsi, 3) } .rax]
#guard (Sel.selectStoreIdx (Sel.kit.ctxOf add3) .w8 (.loc (.reg .rdi)) (.loc (.reg .rsi)) 3 8
    (.imm 7)).toOption ==
  some [.lea .r11 { base := .rdi, disp := 0, index := some (.rsi, 3) },
        .movRI .r10 7, .store64 { base := .r11, disp := 8 } .r10]

end Millipede.X64.Tests.Select
