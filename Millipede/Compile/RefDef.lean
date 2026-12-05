module

public import Millipede.Compile.Lower
public import Millipede.Core.SiteFacts

@[expose] public section

/-!
# Parameter modes of a function with reference parameters

A call with reference parameters passes each `&p` and `&mut p` argument as an address, and the callee
hands its `&mut` parameters back in place and returns only its declared result. `RModes ps os` lists
one mode per parameter, as `RArgs` does without the argument atoms and places, and `RArgs.rmodes`
forgets the atoms and places of a call's arguments. `varRArgs modes` are the arguments that pass a
function's own parameters, which the module compiler uses to lower an export's body.
-/

namespace Millipede

/-- The modes of a function's parameters, one per parameter type in `ps`, where `os` lists the
types of the `&mut` parameters in order. This is data. -/
inductive RModes : List Ty → List Ty → Type 1 where
  | nil : RModes [] []
  /-- an owned parameter -/
  | own {t : Ty} {ps os : List Ty} : RModes ps os → RModes (t :: ps) os
  /-- a shared reference parameter `&t` -/
  | shr {t : Ty} {ps os : List Ty} : RModes ps os → RModes (t :: ps) os
  /-- a mutable reference parameter `&mut t` -/
  | mut {t : Ty} {ps os : List Ty} : RModes ps os → RModes (t :: ps) (t :: os)
deriving DecidableEq

/-- The modes of the parameters, in order. -/
def RModes.kinds : {ps os : List Ty} → RModes ps os → List Mode
  | _, _, .nil => []
  | _, _, .own m => .own :: m.kinds
  | _, _, .shr m => .shr :: m.kinds
  | _, _, .mut m => .mut :: m.kinds

/-- The modes of a call's arguments, without their atoms and places. -/
def RArgs.rmodes {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → RModes ps os
  | _, _, .nil => .nil
  | _, _, .own _ as => .own as.rmodes
  | _, _, .shr _ as => .shr as.rmodes
  | _, _, .mut _ as => .mut as.rmodes

/-- The arguments that pass the parameters `ps` themselves, in scope `varTypes` through the
embedding `emb` of the parameters: each parameter is passed in its mode as the variable that `emb`
gives for it. -/
def varRArgsF {varTypes : List Ty} : {ps os : List Ty} → (emb : {t : Ty} → Mem t ps → Mem t varTypes) →
    RModes ps os → RArgs varTypes ps os
  | _, _, _, .nil => .nil
  | _, _, emb, .own m => .own (.var (emb .here)) (varRArgsF (fun x => emb (.there x)) m)
  | _, _, emb, .shr m => .shr (.var (emb .here)) (varRArgsF (fun x => emb (.there x)) m)
  | _, _, emb, .mut m => .mut (.var (emb .here)) (varRArgsF (fun x => emb (.there x)) m)

/-- The arguments of a function's call of itself with its own parameters, in the function's own
scope: parameter `i` is passed in its mode as variable `i`. -/
def varRArgs {ps os : List Ty} (modes : RModes ps os) : RArgs ps ps os := varRArgsF id modes

theorem varRArgsF_rmodes {varTypes : List Ty} : {ps os : List Ty} →
    (emb : {t : Ty} → Mem t ps → Mem t varTypes) → (m : RModes ps os) → (varRArgsF emb m).rmodes = m
  | _, _, _, .nil => rfl
  | _, _, emb, .own m => by simp [varRArgsF, RArgs.rmodes, varRArgsF_rmodes _ m]
  | _, _, emb, .shr m => by simp [varRArgsF, RArgs.rmodes, varRArgsF_rmodes _ m]
  | _, _, emb, .mut m => by simp [varRArgsF, RArgs.rmodes, varRArgsF_rmodes _ m]

/-- The arguments that pass a function's own parameters have the function's modes. -/
@[simp] theorem varRArgs_rmodes {ps os : List Ty} (m : RModes ps os) : (varRArgs m).rmodes = m :=
  varRArgsF_rmodes _ m

end Millipede
