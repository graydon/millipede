module

public import Millipede.Object.ModuleFile
public import Millipede.Top.Driver
public import Millipede.Object.Renumber

@[expose] public section

/-!
# Module assignment by name

`mp_entry%` asks the Core inliner which callees it must leave called, and names each function's
module through a list of pairs that it evaluates at elaboration time. These two functions read
such lists.
-/

namespace Millipede

/-- The module that the list `l` of pairs of a name and a module gives to name `n`, or `d`. -/
def Mod.modOfList (l : List (String × String)) (d n : String) : String :=
  ((l.find? (·.1 == n)).map (·.2)).getD d

/-- Whether name `n` is in `l`. -/
def Mod.inList (l : List String) (n : String) : Bool := l.contains n

end Millipede
