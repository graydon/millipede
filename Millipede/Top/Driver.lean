module

public import Millipede.Top.LedgerTab
public import Millipede.Object.ElfRel.Objects

@[expose] public section

/-!
# The driver's entries

The soundness theorems take `p.Safe` as a premise, so the image of a program whose obligations are
not proved carries no guarantee. The drivers therefore compile only an `Entry`, which cannot be
built without that proof, and the ledger they write names the theorem.
-/

namespace Millipede

/-- A program that the driver may compile, with the proof of `prog.Safe` that the soundness
theorems need as their premise, on a target whose largest size `Word.max` is `2^b - 1` for one of the
entry's widths `b`. -/
structure Entry where
  /-- the name of the image, used by the ledger -/
  name : String
  /-- one line for the ledger -/
  desc : String
  prog : Program
  /-- the widths of a size in bits of the targets that `safe` covers, 32 and 64 for a program
  proved safe without knowing the target's largest size -/
  widths : List Nat
  /-- every obligation of every step holds, for every oracle, on a target of one of `widths` -/
  safe : ∀ b ∈ widths, Word.max = 2 ^ b - 1 → prog.Safe
  /-- the name of the theorem that `safe` cites, which the ledger shows -/
  safeThm : String
  /-- the chain of `requires` from the program's `init` or `step` to the function that needs a
  wider size, empty when `widths` holds both widths -/
  narrow : String
  /-- the program over the library of its named functions, with which the frontend lowers each
  of them once; without it, a callee is lowered at each of its call sites and the copies are
  hoisted -/
  lib : Option (Compile.Lib prog) := none
  /-- the callees that the Core inliner leaves called: the functions that a function of another
  module calls and that are not declared `inline` -/
  noInline : List String := []

/-- The widths of a program proved safe for every target, which `Word.max_cases` covers. -/
def Entry.allWidths : List Nat := [32, 64]

/-- A program proved safe without knowing `Word.max` is safe at both widths. -/
theorem Entry.safe_all {p : Program} (h : p.Safe) : ∀ b ∈ Entry.allWidths, Word.max = 2 ^ b - 1 →
    p.Safe := fun _ _ _ => h

/-- A program proved safe for the targets of one width `b` is safe at the widths `[b]`. -/
theorem Entry.safe_one {p : Program} {b : Nat} (h : Word.max = 2 ^ b - 1 → p.Safe) :
    ∀ c ∈ [b], Word.max = 2 ^ c - 1 → p.Safe := by
  intro c hc; rw [List.mem_singleton.mp hc]; exact h

/-- A program whose `init` is safe and whose `step` is safe from every root and world is `Safe`.
This serves programs without an invariant, such as `Examples.sum`. -/
theorem Program.safe_of_parts (p : Program) (hi : ∀ oracle, p.init.safe oracle .nil .nil World.init)
    (hs : ∀ oracle r w, p.step.safe oracle .nil (.cons r .nil) w) : p.Safe :=
  fun oracle => ⟨hi oracle, fun _ => hs oracle _ _⟩

/-- The optimisation switches of a driver run, read from the environment variable `MP_OPT`, which
is `all`, `none`, `name,…` or `-name,…`. When it is absent every pass is on, and an unknown pass
name is an error. -/
def Opt.Config.fromEnv : IO Opt.Config := do
  match ← IO.getEnv "MP_OPT" with
  | .none => return Opt.Config.all
  | .some s => match Opt.Config.parse s with
    | .ok o => return o
    | .error e => throw (IO.userError e)

/-- The bytes of the data block of `main` of the entry's program. -/
def Entry.mainData (e : Entry) : Nat := e.prog.mainData

/-- The ledger's facts of the entry's program for target `t`, computed with its library's table
when it has one. -/
def Entry.facts (e : Entry) (t : Target) : Ledger.Facts :=
  match e.lib with
  | some l => Ledger.Facts.ofT l.T e.prog t
  | none => Ledger.Facts.of e.prog t

/-- The extern symbols of the entry's program, computed with its library's table when it has
one. -/
def Entry.externs (e : Entry) : List String :=
  match e.lib with
  | some l => e.prog.externsT l.T
  | none => e.prog.externs

/-- The C functions of the entry's program, computed with its library's table when it has one. -/
def Entry.cExts (e : Entry) : List (String × CExt) :=
  match e.lib with
  | some l => e.prog.cExtsT l.T
  | none => e.prog.cExts

/-- How the program of a unit with C functions `cs` and Lin stack bound `stack` bounds its stack
when it runs from a system linker's executable: by `stack` bytes when every C function declares
its stack, and otherwise by the system linker's default stack, naming the C functions without a
declared stack. -/
def objStackText (cs : List (String × CExt)) (stack : Nat) : String :=
  match cs.filter (·.2.stack.isNone) with
  | [] => s!"at most {stack} bytes"
  | undeclared => s!"no bound: the object relies on the system linker's default stack, because " ++
    s!"{", ".intercalate (undeclared.map (·.1))} declare{if undeclared.length == 1 then "s" else ""} no stack"

/-- The options `o` with the entry's callees that the Core inliner leaves called. -/
def Entry.options (e : Entry) (o : Compile.Options) : Compile.Options :=
  { o with opt := { o.opt with noInline := e.noInline } }

end Millipede
