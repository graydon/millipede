module

public import Millipede.Compile.LinSyntax
public import Millipede.Core.Memory
public import Millipede.Backend.Asm
public import Millipede.Object.Link

/-!
# What a selector's correctness is stated over

The pieces of the statement of selection that every target shares: where code is placed, Lin's
view of the machine's memory, the symbols a function calls, and an assembled function's bytes
patched as the linker patches them.
-/

namespace Millipede.Backend

/-- A piece of loaded code: its address and its bytes. This is data. -/
public structure CodePiece where
  /-- the address of the first byte -/
  base : Nat
  /-- the bytes -/
  bytes : List UInt8
  deriving DecidableEq, Repr, Inhabited

/-- Where a function's code sits, what its calls reach, and the code of the program as the loader
placed it. This is data the linker and loader fix. -/
public structure Placement where
  /-- the address of the function's first byte -/
  codeBase : Nat
  /-- the address of each symbol the function may call -/
  symbolAddr : String → Option Nat
  /-- the stack a call of each symbol may use below the caller's, its return address included -/
  symbolStack : String → Nat
  /-- the pieces of code loaded in memory: this function's and its callees' -/
  code : List CodePiece := []

/-- Lin's view of the machine's memory: outside the `hidden` addresses Lin's bytes are the
machine's, Lin can access no hidden address, and every address Lin may read or write the machine
may read or write. This is proof-only evidence. -/
public structure MemView (linMem machMem : Memory) (hidden : Nat → Bool) : Prop where
  /-- the bytes agree outside the hidden addresses -/
  agree : ∀ addr, hidden addr = false → machMem.bytes addr = linMem.bytes addr
  /-- Lin reads only what the machine reads, and nothing hidden -/
  readable :
    ∀ addr, linMem.readable addr 1 = true → machMem.readable addr 1 = true ∧ hidden addr = false
  /-- Lin writes only what the machine writes -/
  writable : ∀ addr, linMem.writable addr 1 = true → machMem.writable addr 1 = true

/-- Whether an address lies in `[low, low + count)`. -/
@[expose]
public def inRange (low count addr : Nat) : Bool :=
  low ≤ addr && addr < low + count

/-- The caller's memory with the bytes of the data block taken from the machine's memory at
entry, so a read of the block before a write gives the word the machine reads. -/
@[expose]
public def withMachineBlock (linMem machMem : Memory) (addr bytes : Nat) : Memory :=
  { linMem with
    bytes := fun a => if addr ≤ a ∧ a < addr + bytes then machMem.bytes a else linMem.bytes a }

/-- The symbols the `call` instructions of Lin code name, in order. -/
@[expose]
public def callSyms {L : Type} (code : List (Lin.Instr L)) : List String :=
  code.filterMap fun
    | .call sym _ _ _ => some sym
    | _ => none

/-- The callee symbol of a `call` instruction, or `none` for any other instruction. -/
@[expose]
public def callSym? {L : Type} : Lin.Instr L → Option String
  | .call sym _ _ _ => some sym
  | _ => none

/-- The symbol of a `call` instruction of the code is among the code's `callSyms`. -/
public theorem mem_callSyms {L : Type} {code : List (Lin.Instr L)} {instr : Lin.Instr L}
    {sym : String} (mem : instr ∈ code) (isCall : callSym? instr = some sym) :
    sym ∈ callSyms code := by
  cases instr <;> simp only [callSym?, reduceCtorEq, Option.some.injEq] at isCall
  subst isCall
  exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩

/-- The bytes of an assembled function with each call's relocation applied as the linker applies
it, against the symbol's address in the placement, or `none` when a symbol has no address or
the linker would refuse the relocation. -/
@[expose]
public def patchedBytes (placement : Placement) (asm : AsmOut) : Option (List UInt8) :=
  asm.relocs.foldlM (init := asm.bytes) fun bytes reloc => do
    let target ← placement.symbolAddr reloc.symbol
    let request : Linker.FieldRequest :=
      { kind := reloc.kind, target, place := placement.codeBase + reloc.offset,
        addend := reloc.addend }
    let field ← (Linker.relocField request true).toOption
    some (Linker.patch bytes reloc.offset field)

end Millipede.Backend
