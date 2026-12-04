module

public import Tests.Build
public import Tests.Sep.C
public import Millipede.Object.ModuleProof
meta import Tests.Build
meta import Tests.Sep.C
meta import Millipede.Object.ModuleProof

@[expose] public section

/-!
# The compiler that compiles module by module, in process

`Tests.splitCompile` checks that the program the modules make together renumbers the linearized
program before it compiles the modules, and then links them. This file runs it on the program of
Tests/Sep/C.lean, with each function in the module named by its declaration's namespace, on both
targets and under several settings of the options. It shows that the check refuses a numbering
that does not renumber the program, and that the link keeps the order of compilation, in which
each module comes after the modules it imports from, and reorders the modules otherwise. Under the
standard convention a function that nothing in its module calls takes its word parameters in the
System V argument registers, and a function whose parameter is live across a call compiles because
its module copies the parameter at the function's entry. Such a function also has its C name, a
second symbol at its address through which C calls it. A program whose entry function has a data
block compiles module by module, and the check refuses an entry function without those bytes.
A function that calls another of its module many times still comes after it in the module. A
module's signature records the stack each function uses with its imports counted at their recorded
stacks, and the compile refuses a function whose stack exceeds 2^47 bytes.
-/

namespace Millipede.Tests.Sep.Modular

open Millipede

/-- The namespace of a table name, which serves as its module. -/
def modOfName (n : String) : String :=
  let parts := (siteBase n).splitOn "."
  ".".intercalate (parts.take (parts.length - 1))

/-- The options `o` with every function that another module calls kept from the inliner, as if no
function were declared `inline`, so that no module gets a private copy of another's function and
every such call stays a call between modules. -/
def acrossAll (o : Compile.Options) : Compile.Options :=
  { o with opt := { o.opt with noInline := Opt.noInlineOf C.prog modOfName "top" fun _ => false } }

/-- info: [true] -/
#guard_msgs in
#eval [x64Linux].map fun t =>
  (Tests.splitCompile (acrossAll {}) modOfName "top" [] C.prog t).toBool

/-- Whether the modules of `C.prog` renumber its linearized program, when `zero` sets the entry
function's data block to no bytes, as a module path that drops `main`'s data would. -/
def entryDataFolds (zero : Bool) : Bool :=
  match Compile.lowerAt C.prog with
  | .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l (Mod.coreDefs C.prog) with
    | .ok srcs =>
      let srcs := if zero then srcs.map fun s => { s with top := s.top.map ({ · with data := 0 }) } else srcs
      Mod.foldCheck l (Mod.combined srcs).1 id
    | .error _ => false
  | .error _ => false

-- `main` of `C.prog` has a data block, the module path gives the entry function its bytes and the
-- program compiles module by module; an entry function without them does not renumber the
-- program, so the module path refuses it.
#guard C.prog.mainData > 0
#guard entryDataFolds false && !entryDataFolds true
#guard (Mod.driverSplit {} modOfName "top" [] C.prog x64Linux).toBool
#guard (Tests.splitCompile {} modOfName "top" [] C.prog x64Linux).toBool

-- A function that calls another function of its module twenty times comes after it in the
-- module, because the walk that orders a module's functions reads each call once and runs until
-- it has placed every function.
#guard Mod.ownOrder (fun i => if i = 0 then "g" else "f")
  (fun i => if i = 1 then List.replicate 20 0 else []) [0, 1] == [0, 1]

/-- info: [[true], [true], [true]] -/
#guard_msgs in
#eval [({ idOps := false, branches := false } : Compile.Options), { regs := some 2 },
    { jumps := false, copies := false }].map fun o =>
  [x64Linux].map fun t =>
    (Tests.splitCompile (acrossAll o) modOfName "top" [] C.prog t).toBool

/-- Whether the modules come in order and whether they link, in the order of compilation and
reversed. -/
def orderOn (t : Target) : List Bool :=
  match Mod.Tgt.of? t {}, Compile.lowerAt C.prog with
  | some T, .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l (Mod.coreDefs C.prog) with
    | .ok srcs => match Mod.compileAll T {} srcs with
      | .ok outs =>
        let ok := fun ms : List Mod.Out =>
          Mod.inOrder ms fun n => ((Mod.mapOfList (Mod.expList ms))[n]?).map (·.1)
        [ok outs, ok outs.reverse, (Mod.link T outs).toBool, (Mod.link T outs.reverse).toBool]
      | .error _ => []
    | .error _ => []
  | _, _ => []

/-- info: [[true, false, true, true]] -/
#guard_msgs in
#eval [x64Linux].map orderOn

/-- The linearized program and the program its modules make together, with the numbering. -/
def parts : Option (Lin.Prog × Lin.Prog × (Nat → Nat)) :=
  match Compile.lowerAt C.prog with
  | .error _ => none
  | .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l (Mod.coreDefs C.prog), Mod.tableNames l.tab.funs.toArray with
    | .ok srcs, .ok names =>
      let (Q, idx) := Mod.combined srcs
      let renumbering := fun i => if i < l.tab.funs.length then idx.getD (names[i]?.getD "") 0
        else idx.getD Mod.entrySym 0
      some (Lin.linearizeTab l.tab l.mainData, Q, renumbering)
    | _, _ => none

/-- info: (true, false, false) -/
#guard_msgs in
#eval match parts with
  | some (P, Q, renumbering) =>
    -- the numbering checks; numbering every function one higher, or swapping the first two, does not
    (Lin.Renum.check P Q renumbering, Lin.Renum.check P Q (renumbering · + 1),
      Lin.Renum.check P Q fun i => if i = 0 then renumbering 1 else if i = 1 then renumbering 0 else renumbering i)
  | none => (false, true, true)

/-- A module of one function, `add2`, which adds its two word parameters and which nothing in the
module calls, where every call of it passes the `w` argument words that the source records. -/
def add2Src (w : Nat) : Mod.Src :=
  { prog := "p", name := "m", imports := [], deps := [], top := none, info := none,
    fns := [{ name := "add2", frame := Flat.FR + 3, data := 0, words := w, ret := [.slot (Flat.FR + 2)],
              body := .bin .add (Flat.FR + 2) (.slot Flat.FR) (.slot (Flat.FR + 1)) }] }

/-- The registers of `add2`'s two parameters at its entry, as the x64 module compile under the
standard convention records them in its signature. -/
def add2Regs (w : Nat) : Option (List X64.Reg) :=
  let o : Compile.Options := {}
  match Mod.compile (Mod.x64Tgt o) o (add2Src w) (fun _ => none) with
  | .ok out => out.exports.head?.bind fun s =>
      [Flat.FR, Flat.FR + 1].mapM fun y => (s.entry.lookup y).map (X64.loc (Compile.x64K o))
  | .error _ => none

/-- The slots that `add2` zeroes at its entry, as its signature records them. -/
def add2Zeros (w : Nat) : Option (List Nat) :=
  match Mod.compile (Mod.x64Tgt {}) {} (add2Src w) (fun _ => none) with
  | .ok out => out.exports.head?.map (·.zeros)
  | .error _ => none

-- Nothing in its module calls `add2`, and its two word parameters still arrive in `rdi rsi`,
-- because the pins follow the argument words its source records, and it zeroes nothing at its
-- entry. With 0 recorded words its zeros would cover its parameters, so the compile refuses it.
#guard add2Regs (Flat.FR + 2) == some [.rdi, .rsi]
#guard add2Zeros (Flat.FR + 2) == some []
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

/-- On target `t` under the standard convention, the passes of module A, which holds `twist`,
whose first parameter is live across its call of `mix`: whether an entry copy was inserted,
whether the allocation passes the convention's argument check, and whether an allocation of the
functions without the copies would pass it. -/
def twistCopies (t : Target) : List Bool :=
  let o : Compile.Options := {}
  match Mod.Tgt.of? t o, Compile.lowerAt C.prog with
  | some T, .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l (Mod.coreDefs C.prog) with
    | .ok (sA :: _) =>
      let ws := Mod.argWordsAt sA.words 0
      match Mod.passes T o (fun _ => none) 0 ws sA.lin with
      | .ok ps =>
        let a := Mod.attempt T o (fun _ => none) 0 ps.qb { T.cls with words := some ws }
        [ps.q != ps.qb, T.argsOk ps.lv 0 ps.p, a.2.2.2 && T.argsOk a.2.2.1 0 a.1]
      | .error _ => []
    | _ => []
  | _, _ => []

-- Under the standard convention the program compiles module by module on both targets. In module
-- A the copy at `twist`'s entry is what lets the allocation pass the argument check.
/-- info: [true] -/
#guard_msgs in
#eval [x64Linux].map fun t =>
  (Tests.splitCompile (acrossAll {}) modOfName "top" [] C.prog t).toBool
/-- info: [[true, true, false]] -/
#guard_msgs in
#eval [x64Linux].map twistCopies

/-- `add2`'s signature, compiled with its recorded argument words, with its recorded stack set to
`n` bytes. -/
def add2Sig (n : Nat) : Option Mod.Sig :=
  match Mod.compile (Mod.x64Tgt {}) {} (add2Src (Flat.FR + 2)) (fun _ => none) with
  | .ok out => out.exports.head?.map fun sg => { sg with stack := n }
  | .error _ => none

/-- A module of one function, `call2`, which passes its two word parameters to the import `add2`
and returns its result. -/
def call2Src : Mod.Src :=
  { prog := "p", name := "n", imports := ["add2"], deps := ["m"], top := none, info := none,
    fns := [{ name := "call2", frame := Flat.FR + 3, data := 0, words := Flat.FR + 2,
              ret := [.slot (Flat.FR + 2)],
              body := .call 0 ((List.range (Flat.FR + 2)).map .slot) (Flat.FR + 2) }] }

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
