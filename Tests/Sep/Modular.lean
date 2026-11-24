import Tests.Sep.C
import Millipede.Object.ModuleProof

/-!
# The compiler that compiles module by module, in process

`compileModular` checks that the program the modules make together renumbers the linearized
program before it compiles the modules, and after the link it checks with `Mod.agree` that the
linked bytes are those of the whole-program backend on the modules' allocated functions. This file
runs it on the program of Tests/Sep/C.lean, with each function in the module named by its
declaration's namespace, on both targets and under several settings of the options, and shows
that the first check refuses a numbering that does not renumber the program and the second refuses
bytes that differ from the whole program's.
-/

namespace Millipede.Tests.Sep.Modular

open Millipede

/-- The namespace of a table name, which serves as its module. -/
def modOfName (n : String) : String :=
  let parts := ((n.splitOn "#").headD n).splitOn "."
  ".".intercalate (parts.take (parts.length - 1))

/-- info: [true, true] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t =>
  (compileModular {} modOfName "top" [] C.prog t).toBool

/-- info: [[true, true], [true, true], [true, true], [true, true], [true, true], [true, true]] -/
#guard_msgs in
#eval [({ regalloc := false } : Compile.Options), { memBase := false },
    { idOps := false, branches := false }, { regs := some 2, cregs := some 0 },
    { callerFirst := some true }, { jumps := false, copies := false }].map fun o =>
  [x64Linux, arm64Linux].map fun t => (compileModular o modOfName "top" [] C.prog t).toBool

/-- `Mod.agree` on the modules' linked bytes, and on those bytes with one more byte or with the
last byte changed. -/
def agreeOn (t : Target) : List Bool :=
  match Mod.Tgt.of? t {}, Compile.lowerAt C.prog with
  | some T, .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l with
    | .ok srcs => match Mod.compileAll T {} srcs with
      | .ok outs => match Mod.link T outs with
        | .ok bs =>
          let Q := (Mod.combined srcs).1
          [bs, bs ++ [0], bs.dropLast ++ [bs.getLastD 0 + 1]].map fun b =>
            (Mod.agree T {} srcs outs Q b).toBool
        | .error _ => []
      | .error _ => []
    | .error _ => []
  | _, _ => []

/-- info: [[true, false, false], [true, false, false]] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map agreeOn

/-- The linearized program and the program its modules make together, with the numbering. -/
def parts : Option (Lin.Prog × Lin.Prog × (Nat → Nat)) :=
  match Compile.lowerAt C.prog with
  | .error _ => none
  | .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l, Mod.canonNames l.tab.funs.toArray with
    | .ok srcs, .ok names =>
      let (Q, idx) := Mod.combined srcs
      let π := fun i => if i < l.tab.funs.length then idx.getD (names[i]?.getD "") 0
        else idx.getD Mod.entrySym 0
      some (Lin.linearizeTab l.tab l.memBytes, Q, π)
    | _, _ => none

/-- info: (true, false, false) -/
#guard_msgs in
#eval match parts with
  | some (P, Q, π) =>
    -- the numbering checks; numbering every function one higher, or swapping the first two, does not
    (Lin.Renum.check P Q π, Lin.Renum.check P Q (π · + 1),
      Lin.Renum.check P Q fun i => if i = 0 then π 1 else if i = 1 then π 0 else π i)
  | none => (false, true, true)

end Millipede.Tests.Sep.Modular
