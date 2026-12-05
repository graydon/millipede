module

public import Millipede.Top.Compile

@[expose] public section

/-!
# The driver's entries

The soundness theorems take `p.Safe` as a premise, so the image of a program whose obligations are
not proved carries no guarantee. A registry of programs to build therefore holds only `Entry`
values, which `mp_entry%` builds and which cannot be built without that proof. `mp_entry%` also
asks the Core inliner which callees it must leave called, and names each function's module
through a list of pairs that it evaluates at elaboration time with `Mod.modOfList`.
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

/-- The options `o` with the entry's callees that the Core inliner leaves called. -/
def Entry.options (e : Entry) (o : Compile.Options) : Compile.Options :=
  { o with opt := { o.opt with noInline := e.noInline } }

/-- The module that the list `l` of pairs of a name and a module gives to name `n`, or `d`. -/
def Mod.modOfList (l : List (String × String)) (d n : String) : String :=
  ((l.find? (·.1 == n)).map (·.2)).getD d

/-- Whether name `n` is in `l`. -/
def Mod.inList (l : List String) (n : String) : Bool := l.contains n

end Millipede
