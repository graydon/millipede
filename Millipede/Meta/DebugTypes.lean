module

public import Lean
public import Millipede.Meta.Basic
public meta import Millipede.Meta.Basic

@[expose] public meta section

/-!
# Debug types of `mp def`s

`debug_types% [f, g]` is the type table and the register parameters that the debug information
of a module gives the named functions, as a `Millipede.Debug.SrcTypes`. The table holds the type
of each parameter that a function receives in an argument register and, recursively, the types of
the fields and elements of those types. A structure with `deriving Data` becomes a C structure
whose size and field offsets are read from its `Data.shape`, so the debugger sees the layout that
the compiled code uses. A field whose type the table cannot describe, such as an enum, keeps its
offset and gets no member. An enum becomes a structure of its size without members.

A parameter is in the System V argument register of its position among the parameters, counting
from `rdi`, when each parameter before it is one word: a scalar, or a reference to a structure or
an array, which is passed as a pointer. The parameters from the first one of another kind on get
no location.
-/

namespace Millipede.Meta

open Lean Elab Term

/-- The type table being built: each entry's term and its key, which names the type. -/
structure TyTable where
  /-- the terms of the entries, of type `Millipede.Debug.DTy` -/
  terms : Array Term := #[]
  /-- the key of each entry -/
  keys : Array String := #[]

/-- The entry with key `key`, added with the term that `mk` gives unless the table has one. -/
def TyTable.intern (key : String) (mk : StateT TyTable TermElabM (Option Term)) :
    StateT TyTable TermElabM (Option Nat) := do
  if let some i := (← get).keys.idxOf? key then return some i
  let some t ← mk | return none
  modify fun tb => { terms := tb.terms.push t, keys := tb.keys.push key }
  return some ((← get).terms.size - 1)

/-- The C name, size and signedness of an integer carrier type. -/
def intOf : Name → Option (String × Nat × Bool)
  | ``UInt8 => some ("unsigned char", 1, false)
  | ``UInt16 => some ("unsigned short", 2, false)
  | ``UInt32 => some ("unsigned int", 4, false)
  | ``UInt64 => some ("unsigned long", 8, false)
  | ``Int8 => some ("signed char", 1, true)
  | ``Int16 => some ("short", 2, true)
  | ``Int32 => some ("int", 4, true)
  | ``Int64 => some ("long", 8, true)
  | _ => none

/-- The entry of a base type. -/
def baseEntry (name : String) (size : Nat) (signed : Bool) : StateT TyTable TermElabM (Option Nat) :=
  TyTable.intern name do
    return some (← `($(mkIdent `Millipede.Debug.DTy.base) $(quote name) $(quote size)
      $(quote signed)))

/-- The C name of a scalar surface type, with its size and signedness. -/
def scalarOf : STy → Option (String × Nat × Bool)
  | .u64 | .usize => some ("unsigned long", 8, false)
  | .bool => some ("_Bool", 1, false)
  | .other _ carrier _ _ => carrier.constName?.bind intOf
  | _ => none

mutual
/-- The index of the entry of type `t`, adding it and the entries it refers to, or none for a type
the table does not describe. -/
partial def tyIdx (t : STy) : StateT TyTable TermElabM (Option Nat) := do
  if let some (n, sz, sg) := scalarOf t then return ← baseEntry n sz sg
  match t with
  | .arr e n =>
    let some count := (← instantiateMVars n).nat? | return none
    let some ei ← tyIdx e | return none
    TyTable.intern s!"{(← get).keys[ei]!}[{count}]" do
      return some (← `($(mkIdent `Millipede.Debug.DTy.array) $(quote ei) $(quote count)))
  | .adt n _ cargs _ => if cargs.isEmpty then adtIdx n else return none
  | _ => return none

/-- The index of the entry of the closed data type `n`: a structure with a member per field that
the table describes, or a structure without members for an enum. -/
partial def adtIdx (n : Name) : StateT TyTable TermElabM (Option Nat) := do
  let env ← getEnv
  let key := n.toString
  if let some i := (← get).keys.idxOf? key then return some i
  let mut members : Array Term := #[]
  if isStructure env n then
    for (f, k) in (getStructureFields env n).toList.zipIdx do
      let some proj := getProjFnForField? env n f | continue
      let fty ← Meta.forallTelescope (← Meta.inferType (mkConst proj)) fun _ b => pure b
      let some s ← exprToSTy fty | continue
      let some ti ← tyIdx s | continue
      members := members.push (← `(($(quote k), $(quote f.toString), $(quote ti))))
  let membersT := members
  TyTable.intern key do
    return some (← `($(mkIdent `Millipede.Debug.structOf) $(quote (n.componentsRev.headD n).toString)
      ($(mkIdent ``Millipede.Data.shape) $(mkIdent n)) [$membersT,*]))
end

/-- The DWARF numbers of the System V argument registers in order: `rdi rsi rdx rcx r8 r9`. -/
def argRegs : List Nat := [5, 4, 1, 2, 8, 9]

/-- The register parameters of the `mp def` `f`, each a term of type `Millipede.Debug.DParam`. -/
def paramsOf (f : FnInfo) : StateT TyTable TermElabM (Array Term) := do
  let mut out : Array Term := #[]
  for ((x, t, m), reg) in f.params.toList.zip argRegs do
    let ti? ← match m, t with
      | .own, t => if (scalarOf t).isSome then tyIdx t else pure none
      | _, .adt .. | _, .arr .. => do
        let some ei ← tyIdx t | pure none
        TyTable.intern s!"{(← get).keys[ei]!}*" do
          return some (← `($(mkIdent `Millipede.Debug.DTy.ptr) $(quote ei)))
      | _, _ => pure none
    let some ti := ti? | break
    out := out.push (← `(⟨$(quote x.toString), $(quote ti), $(quote reg)⟩))
  return out

/-- `debug_types% [f, …]`: the type table and the register parameters of the named `mp def`s, as
a `Millipede.Debug.SrcTypes`. -/
syntax (name := debugTypes) "debug_types% " "[" ident,* "]" : term

@[term_elab debugTypes] def elabDebugTypes : TermElab := fun stx _ => do
  let ids := stx[2].getSepArgs
  let run : StateT TyTable TermElabM (Array Term) := do
    let mut fns : Array Term := #[]
    for id in ids do
      let n ← realizeGlobalConstNoOverload id
      let some (.fn info) := lookupEntry (← getEnv) n
        | throwErrorAt id "`{n}` is not an `mp def`"
      let ps ← paramsOf info
      fns := fns.push (← `(($(quote n.toString), [$ps,*])))
    return fns
  let (fns, tb) ← run.run {}
  elabTerm (← `(({ tys := [$(tb.terms),*], params := [$fns,*] } :
    $(mkIdent `Millipede.Debug.SrcTypes)))) none

end Millipede.Meta
