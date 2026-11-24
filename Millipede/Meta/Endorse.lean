module

public import Lean

@[expose] public meta section

/-!
# The record of endorsements

An endorsement lets a call of one function return results with a lower label than its arguments,
so the flow theorems hold only up to the values the endorsers return, and the user must know where
each endorsement is and why it is legitimate. This module keeps what the commands of
Millipede/Meta/Label.lean record about endorsements, and it prints them for `#mp_endorsements` and
`#mp_report`.

`mp policy p := base endorse f from ℓ to ℓ' because "…" by thm` records one `EndorseDecl` for each
endorsement it declares: the policy, the function, the two labels, the reason, the theorems cited
and where the declaration is written. Each flow check records a `FlowUse`: the policy it was made
under and the endorsements its derivation uses, each with the function in whose body the
endorser is called.
-/

namespace Millipede.Meta.Endorse

open Lean Meta

/-- An endorsement as declared by `mp policy … endorse`. -/
structure EndorseDecl where
  /-- the policy that declares it -/
  policy : Name
  /-- the endorser -/
  fn : Name
  /-- the bound on the arguments' labels and the label of the results, normalised -/
  src : Expr
  dst : Expr
  /-- the two labels as printed -/
  srcS : String
  dstS : String
  reason : String
  thms : Array Name
  /-- the module and line of the declaration -/
  module : Name
  line : Nat
  /-- the endorser was not defined when the endorsement was declared, so its cited theorems are
  the names written, not yet checked; a second record without the flag follows once it is -/
  pending : Bool := false
deriving Inhabited

/-- The endorsements declared so far, in the order of their declarations. -/
initialize endorseDecls : SimplePersistentEnvExtension EndorseDecl (Array EndorseDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- What a flow check used: the declaration whose derivation it is, a function or a program, the
policy, and the endorsements used, each as the endorser's name and the function whose body calls
it. -/
structure FlowUse where
  decl : Name
  pol : Expr
  /-- the policy's endorsements, as the endorser's name and its two labels -/
  ens : List (String × Expr × Expr)
  uses : Array (String × String)
deriving Inhabited

/-- The flow checks made so far. -/
initialize flowUses : SimplePersistentEnvExtension FlowUse (Array FlowUse) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- The declaration of the endorsement of `fn` from `src` to `dst`, if there is one. -/
def findDecl (env : Environment) (fn : String) (src dst : Expr) : Option EndorseDecl :=
  -- the last record, which is the checked one of an endorsement declared before its endorser
  (endorseDecls.getState env).findRev? fun d => d.fn.toString == fn && d.src == src && d.dst == dst

/-- The last two components of a declaration name, such as `KReq.parseAt`. -/
def short (s : String) : String :=
  let cs := s.splitOn "."
  ".".intercalate (cs.drop (cs.length - 2))

/-- The lines that describe one endorsement. -/
def describe (d : EndorseDecl) : List String :=
  [s!"endorse {short d.fn.toString} from {d.srcS} to {d.dstS}",
   s!"  because \"{d.reason}\"",
   if d.thms.isEmpty then "  cites no theorem"
   else s!"  by {", ".intercalate (d.thms.toList.map fun n => short n.toString)}",
   s!"  declared in `{d.policy}` at {d.module}:{d.line}"]

/-- The functions, without repetition, in whose bodies the endorser `fn` is called. -/
def sitesOf (u : FlowUse) (fn : String) : List String :=
  u.uses.foldl (fun acc (e, s) => if e == fn && !acc.contains (short s) then acc ++ [short s]
    else acc) []

/-- The declarations of the endorsements `ens` of a policy. -/
def declsOf (env : Environment) (ens : List (String × Expr × Expr)) : List EndorseDecl :=
  ens.filterMap fun (fn, src, dst) => findDecl env fn src dst

/-- The report of the flow check of `decl`: the endorsements its derivation uses, with where each
is called, and those of its policy that it does not use. Empty when `decl` was not checked. -/
def reportLines (env : Environment) (decl : Name) : MetaM (List String) := do
  let some u := (flowUses.getState env).find? (·.decl == decl) | return []
  let ds := declsOf env u.ens
  let polS := toString (← ppExpr u.pol)
  let used := ds.filter fun d => !(sitesOf u d.fn.toString).isEmpty
  let unused := ds.filter fun d => (sitesOf u d.fn.toString).isEmpty
  let mut out := [s!"information flow under `{polS}`: {used.length} endorsement(s) used"]
  for d in used do
    out := out ++ (describe d).map ("  " ++ ·) ++
      [s!"    called in {", ".intercalate ((sitesOf u d.fn.toString).map (s!"`{·}`"))}"]
  for d in unused do
    out := out ++ [s!"  unused: endorse {short d.fn.toString} from {d.srcS} to {d.dstS} \
      (declared in `{d.policy}`)"]
  return out

end Millipede.Meta.Endorse
