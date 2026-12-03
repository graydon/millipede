module

public import Millipede.Object.Prune
public import Tests.Sep.Modular
meta import Millipede.Object.Prune
meta import Tests.Sep.Modular

@[expose] public section

/-!
# Tests for keeping the functions a program calls

The program `P` has four functions. Function 0 is a leaf that function 2 calls, function 1 calls
function 0 and nothing calls it, function 2 calls function 0, and function 3, the entry, calls
function 2. Keeping functions 0, 2 and 3 numbers them 0, 1 and 2 and renames the entry's call.
The check refuses a set of kept functions that drops a reached function, or that keeps a function
whose callee it drops, so a marking pass that loses a reached function is caught.

The module link marks the functions that the entry reaches from the frames and callees the modules
record, and links only their objects. The program of Tests/Sep/C.lean compiled module by module
with the library function `A.extra` added, which nothing calls, links to the same bytes as
without it.
-/

namespace Millipede.Tests.Prune

open Millipede Lin

def leaf : Lin.Fn := ⟨"leaf", 1, [.mov 0 (.imm 7), .ret], [.slot 0], 0⟩
def dead : Lin.Fn := ⟨"dead", 1, [.call 0 [] 0, .ret], [.slot 0], 0⟩
def mid : Lin.Fn := ⟨"mid", 1, [.call 0 [] 0, .ret], [.slot 0], 0⟩
def top : Lin.Fn := ⟨"top", 1, [.call 2 [] 0, .ret], [.slot 0], 0⟩

def P : Lin.Prog := ⟨[leaf, dead, mid, top], 3⟩

/-- The functions the entry reaches. -/
def keep : Nat → Bool := fun i => i != 1

example : (P.keepOnly keep).funs = [leaf, mid, ⟨"top", 1, [.call 1 [] 0, .ret], [.slot 0], 0⟩] ∧
    (P.keepOnly keep).main = 2 := by
  decide

/-- The program with the kept functions refines the program. -/
def lock : RegAlloc.Lock P (P.keepOnly keep) 0 0 :=
  (keepOnly_renum (by decide)).lock fun hw =>
    (keepOnly_renum (by decide)).wf (fun _ _ hj => keepOnly_onto hj) hw

/-- A set of kept functions that drops the reached leaf, the seeded bug of a marking pass, fails
the check, and so does one that keeps the dead function but not its callee. -/
example : keepOk P (fun i => i == 2 || i == 3) = false := by decide
example : keepOk P (fun i => i == 1 || i == 2 || i == 3) = false := by decide
example : keepOk P keep = true := by decide

/-! ## The marks of the module link -/

/-- The frames and callees of `P`, as the link reads them from the modules. -/
def fc : List (Nat × List Nat) := P.funs.map fun f => (f.frame, Mod.callees f)

/-- info: [true, false, true, true] -/
#guard_msgs in
#eval (List.range 4).map (Mod.reachFc fc 3)

/-- The link's check accepts its marks and refuses marks that drop the reached leaf. -/
example : Mod.keepFcOk fc (Mod.reachFc fc 3) 3 = true := by decide
example : Mod.keepFcOk fc (fun i => i == 2 || i == 3) 3 = false := by decide

/-! ## A library function that nothing calls -/

/-- `A.extra` as a function added to the program, which nothing calls. -/
def extras : FnTable := [⟨"Millipede.Tests.Sep.A.extra", _, _, Sep.A.extra.exp⟩]

/-- The bytes of code in the objects that the link links for the program of Tests/Sep/C.lean
compiled module by module with the functions `ex` added, or in every object when `all` holds,
which is what the link linked before it left out the objects of functions that nothing calls, and
whether the link succeeds. -/
def textBytes (ex : FnTable) (all : Bool) (t : Target) : Option (Nat × Bool) :=
  match Mod.Tgt.of? t {}, Compile.lowerAt Sep.C.prog with
  | some T, .ok l =>
    match Mod.split Sep.Modular.modOfName "top" "program" ⟨"", "", [], []⟩ (Mod.withExtras [] ex l) (Mod.coreDefs Sep.C.prog ++ ex) with
    | .ok srcs => match Mod.compileAll T {} srcs with
      | .ok outs =>
        let fns := Mod.fnsOf outs
        let main := ((Mod.idxOf fns)[Mod.entrySym]?).getD 0
        let kept := if all then fun _ => true
          else Mod.keptName fns (Mod.reachFc (Mod.fcOf fns) main)
        let text := ((Mod.keptObjs kept outs).flatMap (·.sections)).filter (·.kind == .text)
        some ((text.map (·.bytes.length)).sum, (Mod.linkImage T outs).toBool)
      | .error _ => none
    | .error _ => none
  | _, _ => none

/-- The bytes of code without `A.extra`, with it, and with it and every object linked, on both
targets. -/
def sizes : List (Option (Nat × Bool) × Option (Nat × Bool) × Option (Nat × Bool)) :=
  [x64Linux].map fun t =>
    (textBytes [] false t, textBytes extras false t, textBytes extras true t)

/-- info: [true] -/
#guard_msgs in
#eval sizes.map fun
  | (some (a, true), some (b, true), some (c, _)) => a == b && decide (b < c)
  | _ => false

/-! ## A left-out function that has the name of a linked object

The link refuses modules in which a function it leaves out defines a name that a linked object
also defines, because the linked program is then not the modules' functions whose name the link
defines. Adding a buffer to the entry's module and renaming the object of `A.extra`, which nothing
calls, to the buffer's name gives such a clash, and the link refuses it while it links the
unchanged modules. -/

/-- The name of a buffer that the clash adds to the buffers of the entry's module. -/
def bufSym : String := "mp_buf"

/-- The result of the link of the program of Tests/Sep/C.lean compiled module by module with
`A.extra` added, with the object of every left-out function renamed to a buffer's name
when `clash` holds. -/
def clashLink (clash : Bool) : Except String Unit :=
  match Mod.Tgt.of? x64Linux {}, Compile.lowerAt Sep.C.prog with
  | some T, .ok l =>
    match Mod.split Sep.Modular.modOfName "top" "program" ⟨"", "", [], []⟩ (Mod.withExtras [] extras l) (Mod.coreDefs Sep.C.prog ++ extras) with
    | .ok srcs => match Mod.compileAll T {} srcs with
      | .ok outs =>
        let fns := Mod.fnsOf outs
        let main := ((Mod.idxOf fns)[Mod.entrySym]?).getD 0
        let kept := Mod.keptName fns (Mod.reachFc (Mod.fcOf fns) main)
        let rename := fun (o : Obj) => if clash && !(o.symbols.any fun sy => kept sy.name) then
          o.rename fun _ => bufSym else o
        let outs' := outs.map fun m =>
          { m with fobjs := m.fobjs.map rename,
                   dobj := if clash && m.hasMain then
                     { m.dobj with symbols := m.dobj.symbols ++ [{ name := bufSym, sec := 0, offset := 0 }] }
                   else m.dobj }
        (Mod.linkImage T outs').map fun _ => ()
      | .error e => .error e
    | .error e => .error e
  | _, _ => .error "no target"

/-- info: (Except.ok (), Except.error "link: a function left out of the link has the name of a linked object") -/
#guard_msgs in
#eval (clashLink false, clashLink true)

end Millipede.Tests.Prune
