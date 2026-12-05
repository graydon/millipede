module

public import Tests.Build
public import Tests.Sep.C
public import Millipede.Object.ModuleProof
meta import Tests.Build
meta import Tests.Sep.C
meta import Millipede.Object.ModuleProof

@[expose] public section

/-!
# One module compiled in process

A module of one function, `add2`, which nothing in its module calls, compiles on x64 with its two
word parameters pinned to the System V argument registers, because the pins follow the argument
words its source records, and the compile refuses it when the source records too few. The
function's signature names its source function, and C calls it through a second global symbol, its
C name. A module that imports `add2` records the stack of each of its functions with the import
counted at its recorded stack, and the compile refuses a function whose stack exceeds 2^47 bytes.
-/

namespace Millipede.Tests.Sep.Modular

open Millipede

/-- A module of one function, `add2`, which charges one step and adds its two word parameters and
which nothing in the module calls, where every call of it passes the `w` argument words that the source records. -/
def add2Src (w : Nat) : Mod.Src :=
  { prog := "p", name := "m", imports := [], deps := [], top := none, info := none,
    fns := [{ name := "add2", frame := Flat.FR + 3, data := 0, words := w, ret := [.slot (Flat.FR + 2)],
              body := .seq (.tick .prim) (.bin .add (Flat.FR + 2) (.slot Flat.FR) (.slot (Flat.FR + 1))) }],
    convs := [("add2", ⟨[.word, .word], [0, 0], .words, 8⟩)] }

/-- The registers of `add2`'s two parameters at its entry, as the x64 module compile under the
standard convention records them in its signature. -/
def add2Regs (w : Nat) : Option (List X64.Reg) :=
  let o : Compile.Options := {}
  match Mod.compile (Mod.x64Tgt o) o (add2Src w) (fun _ => none) with
  | .ok out => out.exports.head?.bind fun s =>
      [Flat.FR, Flat.FR + 1].mapM fun y => (s.entry.lookup y).map (X64.loc (Compile.x64K o))
  | .error _ => none

/-- The slots in which every caller of `add2` passes zero, as its signature records them. -/
def add2Zeros (w : Nat) : Option (List Nat) :=
  match Mod.compile (Mod.x64Tgt {}) {} (add2Src w) (fun _ => none) with
  | .ok out => out.exports.head?.map (·.zeros)
  | .error _ => none

-- Nothing in its module calls `add2`, and its two word parameters still arrive in `rdi rsi`,
-- because its signature is the C convention of its two word parameters, in which every caller
-- passes zero in the fixed slots. With 0 recorded words its zeros would cover its parameters, so
-- the compile refuses it.
#guard add2Regs (Flat.FR + 2) == some [.rdi, .rsi]
#guard add2Zeros (Flat.FR + 2) == some (List.range Flat.FR)
#guard match Mod.compile (Mod.x64Tgt {}) {} (add2Src 0) (fun _ => none) with
  | .ok _ => false
  | .error e => (e.splitOn "fewer argument words than the fixed slots").length > 1

-- `add2`'s signature names its source function, whose `requires` a caller establishes, and an
-- instance of a generic function names the generic function.
#guard (match Mod.compile (Mod.x64Tgt {}) {} (add2Src (Flat.FR + 2)) (fun _ => none) with
  | .ok out => out.exports.map (·.source) | .error _ => []) == ["add2"]
#guard Mod.sourceOf "sum#u8" == "sum" && Mod.sourceOf Mod.entrySym == ""

/-- The global symbols of the objects through which C links `add2`'s module under the x64
standard convention, when the source records `w` argument words: each symbol's name, section and
offset. -/
def add2CSyms (w : Nat) : List (String × Nat × Nat) :=
  let o : Compile.Options := {}
  match Mod.compile (Mod.x64Tgt o) o (add2Src w) (fun _ => none) with
  | .ok out => out.cObjs.flatMap fun ob =>
      (ob.symbols.filter (·.global)).map fun sy => (sy.name, sy.sec, sy.offset)
  | .error _ => []

-- C calls `add2` by its C name `mpc_add2`, a second global symbol at `add2`'s address.
#guard match add2CSyms (Flat.FR + 2) with
  | [(n, s, off), (c, s', off')] => n == "add2" && c == "mpc_add2" && s == s' && off == off'
  | _ => false

/-- `add2`'s signature, compiled with its recorded argument words, with its recorded stack set to
`n` bytes. -/
def add2Sig (n : Nat) : Option Mod.Sig :=
  match Mod.compile (Mod.x64Tgt {}) {} (add2Src (Flat.FR + 2)) (fun _ => none) with
  | .ok out => out.exports.head?.map fun sg => { sg with stack := n }
  | .error _ => none

/-- A module of one function, `call2`, which passes its two word parameters to the import `add2`,
with zero in the fixed slots as every call does, and returns its result. -/
def call2Src : Mod.Src :=
  { prog := "p", name := "n", imports := ["add2"], deps := ["m"], top := none, info := none,
    fns := [{ name := "call2", frame := Flat.FR + 3, data := 0, words := Flat.FR + 2,
              ret := [.slot (Flat.FR + 2)],
              body := .seq (.tick (.call 2)) (.call 0 (List.replicate Flat.FR (.imm 0) ++ [.slot Flat.FR, .slot (Flat.FR + 1)]) (Flat.FR + 2)) }],
    convs := [("call2", ⟨[.word, .word], [0, 0], .words, 8⟩)] }

/-- The stacks that `call2`'s module records for its functions, compiled against `add2`'s signature
with a recorded stack of `n` bytes, or the compile's error. -/
def call2Stacks (n : Nat) : Except String (List Nat) :=
  match add2Sig n with
  | some sg => (Mod.compile (Mod.x64Tgt {}) {} call2Src
      (fun x => if x == "add2" then some sg else none)).map fun out => out.exports.map (·.stack)
  | none => .error "add2 does not compile"

-- Against an `add2` that uses 64 bytes of stack, `call2` records 128, which adds its own frame and
-- return address; against one that uses 2^48 bytes, the compile refuses `call2`.
/-- info: Except.ok [128] -/
#guard_msgs in
#eval call2Stacks 64

/-- info: Except.error "module n: the stack of [call2] exceeds 2^47 bytes" -/
#guard_msgs in
#eval call2Stacks (2 ^ 48)

end Millipede.Tests.Sep.Modular
