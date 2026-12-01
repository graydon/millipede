module

public import Tests.Sep.C
public import Millipede.Object.ModuleProof
meta import Tests.Sep.C
meta import Millipede.Object.ModuleProof

@[expose] public section

/-!
# The compiler that compiles module by module, in process

`compileModular` checks that the program the modules make together renumbers the linearized
program before it compiles the modules, and then links them. This file runs it on the program of
Tests/Sep/C.lean, with each function in the module named by its declaration's namespace, on both
targets and under several settings of the options. It shows that the check refuses a numbering
that does not renumber the program, and that the link keeps the order of compilation, in which
each module comes after the modules it imports from, and reorders the modules otherwise. The link
sizes the data region from the modules' exported memory needs to `Program.memBytes`, and a wrong
offset or a missing call site in the top module's form, a callee that no module exports and a
lowered exported memory need are each refused. Under the standard convention a function that
nothing in its module calls takes its word parameters in the System V argument registers, and a
function whose parameter is live across a call compiles because its module copies the parameter
at the function's entry. Such a function gets an entry stub through which C calls it.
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

/-- info: [true, true] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t =>
  (compileModular (acrossAll {}) modOfName "top" [] C.prog t).toBool

/-- info: [[true, true], [true, true], [true, true], [true, true], [true, true], [true, true]] -/
#guard_msgs in
#eval [({ abi := false } : Compile.Options), { memBase := false },
    { idOps := false, branches := false }, { regs := some 2 },
    { callerFirst := some true }, { jumps := false, copies := false }].map fun o =>
  [x64Linux, arm64Linux].map fun t =>
    (compileModular (acrossAll o) modOfName "top" [] C.prog t).toBool

/-- Whether the modules come in order and whether they link, in the order of compilation and
reversed. -/
def orderOn (t : Target) : List Bool :=
  match Mod.Tgt.of? t {}, Compile.lowerAt C.prog with
  | some T, .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ C.prog.memForm l with
    | .ok srcs => match Mod.compileAll T {} srcs with
      | .ok outs =>
        let ok := fun ms : List Mod.Out =>
          Mod.inOrder ms fun n => ((Mod.mapOfList (Mod.expList ms))[n]?).map (·.1)
        [ok outs, ok outs.reverse, (Mod.link T outs).toBool, (Mod.link T outs.reverse).toBool]
      | .error _ => []
    | .error _ => []
  | _, _ => []

/-- info: [[true, false, true, true], [true, false, true, true]] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map orderOn

/-- The linearized program and the program its modules make together, with the numbering. -/
def parts : Option (Lin.Prog × Lin.Prog × (Nat → Nat)) :=
  match Compile.lowerAt C.prog with
  | .error _ => none
  | .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ C.prog.memForm l, Mod.tableNames l.tab.funs.toArray with
    | .ok srcs, .ok names =>
      let (Q, idx) := Mod.combined srcs
      let renumbering := fun i => if i < l.tab.funs.length then idx.getD (names[i]?.getD "") 0
        else idx.getD Mod.entrySym 0
      some (Lin.linearizeTab l.tab l.memBytes, Q, renumbering)
    | _, _ => none

/-- info: (true, false, false) -/
#guard_msgs in
#eval match parts with
  | some (P, Q, renumbering) =>
    -- the numbering checks; numbering every function one higher, or swapping the first two, does not
    (Lin.Renum.check P Q renumbering, Lin.Renum.check P Q (renumbering · + 1),
      Lin.Renum.check P Q fun i => if i = 0 then renumbering 1 else if i = 1 then renumbering 0 else renumbering i)
  | none => (false, true, true)

/-- The lowered program, its modules and their compiles for target `t`. -/
def mods (t : Target) : Option (Compile.Lowered × List Mod.Src × List Mod.Out) :=
  match Mod.Tgt.of? t {}, Compile.lowerAt C.prog with
  | some T, .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ C.prog.memForm l with
    | .ok srcs => match Mod.compileAll T {} srcs with
      | .ok outs => some (l, srcs, outs)
      | .error _ => none
    | .error _ => none
  | _, _ => none

/-- The data region's size that the link computes from the modules' exported memory needs, and
`Program.memBytes`. -/
def regions (t : Target) : Option (Nat × Nat) := do
  let (l, _, outs) ← mods t
  let f ← Mod.formOf outs
  pure (Mod.regionOf (Mod.memsOf outs) f, l.memBytes)

-- The link's data region is the program's on both targets, and the form has call sites at nonzero
-- offsets.
/-- info: [true, true] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t => match regions t, mods t with
  | some (a, b), some (_, _, outs) =>
    a == b && b > 0 && ((Mod.formOf outs).map fun (f : MemForm) => f.sites.any (·.1 > 0)).getD false
  | _, _ => false

/-- The data region's size that the module holding the entry function computes from its form, with
the memory needs of the signatures it was compiled against each raised by `more`, next to the size
that the program the modules make together gives its data region. -/
def topNeed (more : Nat) : Option (Nat × Nat) := do
  let (_, srcs, outs) ← mods x64Linux
  let s ← srcs.getLast?
  let out ← outs.getLast?
  let (_, _, f) ← s.top
  pure (Mod.regionOf (Mod.mapOfList (out.imports.map (fun sg => (sg.name, sg.memNeed + more)) ++
    s.memList)) f, (Mod.combined srcs).1.mem)

-- The entry's region from the signatures it was compiled against is the program's, and signatures
-- that each claim 8 more bytes give a larger one, which the link's region would not hold.
/-- info: some (1105, 1105) -/
#guard_msgs in
#eval topNeed 0

/-- info: some (1113, 1105) -/
#guard_msgs in
#eval topNeed 8

/-- The modules `srcs` with the form `f` of the top module changed by `g`. -/
def withForm (g : MemForm → MemForm) (srcs : List Mod.Src) : List Mod.Src :=
  srcs.map fun s => { s with top := s.top.map fun (m, fr, f) => (m, fr, g f) }

/-- The form with every call site at offset zero. -/
def zeroOffsets (f : MemForm) : MemForm := { f with sites := f.sites.map fun (_, n) => (0, n) }

/-- The form without its call sites at a nonzero offset. -/
def dropSites (f : MemForm) : MemForm := { f with sites := f.sites.filter (·.1 == 0) }

-- A wrong offset or a missing call site in the top module's form gives a data region smaller than
-- the program's, and the check of `compileModular` refuses the program the modules make together.
/-- info: [(true, false, true), (true, false, true)] -/
#guard_msgs in
#eval [zeroOffsets, dropSites].map fun g => match parts, Compile.lowerAt C.prog with
  | some (P, _, renumbering), .ok l =>
    match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ C.prog.memForm l with
    | .ok srcs =>
      let Q' := (Mod.combined (withForm g srcs)).1
      (Lin.Renum.check P (Mod.combined srcs).1 renumbering, Lin.Renum.check P Q' renumbering, decide (Q'.mem < P.mem))
    | .error _ => (false, true, false)
  | _, _ => (false, true, false)

/-- The modules `outs` with the top module's form changed by `g`. -/
def outsWithForm (g : MemForm → MemForm) (outs : List Mod.Out) : List Mod.Out :=
  outs.map fun m => { m with mem := m.mem.map g }

/-- The modules `outs` with the memory need of every exported function lowered by one byte. -/
def lowerNeeds (outs : List Mod.Out) : List Mod.Out :=
  outs.map fun m => if m.mem.isSome then m else
    { m with exports := m.exports.map fun s => { s with memNeed := s.memNeed - 1 } }

-- The link refuses a form that names a function no module exports, and a module whose exported
-- memory needs are smaller than those its callers were compiled against.
/-- info: [[true, false, false], [true, false, false]] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t => match Mod.Tgt.of? t {}, mods t with
  | some T, some (_, _, outs) =>
    [(Mod.link T outs).toBool,
     (Mod.link T (outsWithForm (fun f => { f with sites := (0, "nosuch") :: f.sites }) outs)).toBool,
     (Mod.link T (lowerNeeds outs)).toBool]
  | _, _ => []

/-- A module of one function, `add2`, which adds its two word parameters and which nothing in the
module calls, where every call of it passes the `w` argument words that the source records. -/
def add2Src (w : Nat) : Mod.Src :=
  { prog := "p", name := "m", imports := [], deps := [], top := none, info := none,
    fns := [{ name := "add2", frame := Flat.FR + 3, mem := 0, words := w, ret := [.slot (Flat.FR + 2)],
              body := .bin .add (Flat.FR + 2) (.slot Flat.FR) (.slot (Flat.FR + 1)) }],
    wordFns := ["add2"] }

/-- The registers of `add2`'s two parameters at its entry, as the x64 module compile under the
standard convention records them in its signature. -/
def add2Regs (w : Nat) : Option (List X64.Reg) :=
  let o : Compile.Options := { abi := true }
  match Mod.compile (Mod.x64Tgt o) o (add2Src w) (fun _ => none) with
  | .ok out => out.exports.head?.bind fun s =>
      [Flat.FR, Flat.FR + 1].mapM fun y => (s.entry.lookup y).map (X64.loc (Compile.x64K o))
  | .error _ => none

-- Nothing in its module calls `add2`, and its two word parameters still arrive in `rdi rsi`,
-- because the pins follow the argument words its source records. With 0 recorded words they
-- arrive elsewhere.
#guard add2Regs (Flat.FR + 2) == some [.rdi, .rsi]
#guard (add2Regs 0).isSome && add2Regs 0 != some [.rdi, .rsi]

-- `add2`'s signature names its source function, whose `requires` a caller establishes, and an
-- instance of a generic function names the generic function.
#guard (match Mod.compile (Mod.x64Tgt {}) {} (add2Src (Flat.FR + 2)) (fun _ => none) with
  | .ok out => out.exports.map (·.source) | .error _ => []) == ["add2"]
#guard Mod.sourceOf "sum#u8" == "sum" && Mod.sourceOf Mod.entrySym == ""

/-- The entry stubs of `add2`'s module under the x64 standard convention, when the source records
`w` argument words: for each, its symbols, its code bytes with the relocated fields zero, and the
symbols of its relocations. -/
def add2Stubs (w : Nat) : List (List String × List UInt8 × List String) :=
  let o : Compile.Options := { abi := true }
  match Mod.compile (Mod.x64Tgt o) o (add2Src w) (fun _ => none) with
  | .ok out => out.cobjs.map fun ob =>
      (ob.symbols.map (·.name), (ob.sections.head?.map (·.bytes)).getD [], ob.relocs.map (·.sym))
  | .error _ => []

-- C calls `add2` through the stub `mpc_add2`, which puts the data region's address in `rdx`, the
-- argument register after the two parameters, by `lea rdx, [rip + mp_mem]` and jumps to `add2`.
-- Without its recorded argument words `add2` reads its parameters outside the argument registers,
-- so it gets no stub.
/-- info: [(["mpc_add2"], [72, 141, 21, 0, 0, 0, 0, 233, 0, 0, 0, 0], ["mp_mem", "add2"])] -/
#guard_msgs in
#eval add2Stubs (Flat.FR + 2)
#guard add2Stubs 0 == []

/-- On target `t` under the standard convention, the passes of module A, which holds `twist`,
whose first parameter is live across its call of `mix`: whether an entry copy was inserted,
whether the allocation passes the convention's argument check, and whether an allocation of the
functions without the copies would pass it. -/
def twistCopies (t : Target) : List Bool :=
  let o : Compile.Options := { abi := true }
  match Mod.Tgt.of? t o, Compile.lowerAt C.prog with
  | some T, .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ C.prog.memForm l with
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
/-- info: [true, true] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t =>
  (compileModular (acrossAll { abi := true }) modOfName "top" [] C.prog t).toBool
/-- info: [[true, true, false], [true, true, false]] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map twistCopies

end Millipede.Tests.Sep.Modular
