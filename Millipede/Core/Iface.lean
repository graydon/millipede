module

public import Millipede.Compile.SigConv

@[expose] public section

/-!
# Interfaces of imported functions

A module that calls a function of another module knows it only by its interface, which
`IfaceDecl` records: the function's name, its Core signature with the precondition, its
postcondition, its calling convention, the declaration it was built from, and bounds on the cost
and the stack of one call. The importer's compile and proofs never see the function's body. A call
of an import is a Core call by signature, whose meaning is an entry of a function environment
`FEnv`, and the importer's theorems hold for every environment that meets the imports'
postconditions (`FEnv.Meets`).

The calling convention of an interface is a function of the Lean signature's types alone, so an
edit of a body that keeps its type keeps its convention. `SigConv.ofTypes` gives it for a function
whose parameters are all passed by value and `SigConv.ofModes` for one with reference parameters.
A one-word scalar parameter is passed as a word, wherever it stands in the list, as C passes it,
and any other owned parameter as the address of a copy that the caller makes. The result comes back in words when it
is a slot type of at most two words and through memory when it has other bytes. A result with no
bytes comes back as no words from a function whose parameters are all passed by value, and not at
all from a function with reference parameters.
The convention that the compiler computes from a body agrees with it whenever the body leaves
every such word parameter unaddressed and can compute such a result into frame slots.

The bounds of an interface are `CostExp`s over the call's arguments, in which `word i` is the value
of parameter `i` when it is a scalar and `len j` the number of elements of parameter `j` when it is
an array. A bound is meant to be linear in these magnitudes (`CostExp.isLinear`), and a missing
bound means that the interface gives none. An interface also declares a ceiling, which bounds the
steps of every call, and a stack ceiling, which bounds its stack bytes. A call of an import is
charged the smaller of the interface's cost bound at its arguments and its ceiling
(`IfaceDecl.callCost`).

## Theorem map

`IfaceDecl.Implies` relates an exporter's interface to an importer's view of it, and the link
proof uses it; `IfaceDecl.Implies.refl` says that an interface implies itself.
`FnDef.conv_ofTypes` and `RefDef.conv_ofModes` say that the body's convention is the types' when
the body keeps exactly the word parameters in frame slots and returns exactly the word results in
words. `MpDef.LSafe.Statement` is the open safety of a body that calls by signature, under every
environment that meets the callees' postconditions.
-/

namespace Millipede

namespace Mod

/-- The Lean declaration that a function of a module was built from, which the frontend records:
its full name and a hash of the declaration's interface. The link compares the declaration that an
importing module took a function to be with the one its exporting module was built from, and it
trusts that equal names and hashes mean one interface. This is data. -/
structure Decl where
  /-- the declaration's full Lean name -/
  name : String
  /-- a hash of the declaration's type, `requires` and `ensures`, and of its body only when it is
  declared `inline` -/
  hash : UInt64
deriving Repr, Inhabited, DecidableEq

end Mod

/-! ## The calling convention from the types -/

/-- Whether parameter `j` of types `params` is passed as a word, which it is when it is a one-word
scalar. The C rule has no limit on the position, so the word of a parameter past the argument
registers is passed on the stack. -/
def Ty.wordAt (params : List Ty) (j : Nat) : Bool :=
  (params.getD j .unit).wordTy

/-- The way a function whose parameters are all passed by value returns a result of type `r`: in
words when the result is a slot type of at most two words or has no bytes, and otherwise through
the result pointer. -/
def RetWay.ofValue (r : Ty) : RetWay :=
  if Flat.refWordRet r || r.size == 0 then .words else .ptr

/-- A `Result ε α` that frame slots can hold (`Ty.slotSum`) and that has at most two words comes
back in words, as C returns a two-word value in two registers. Such a sum is a slot type, which
is what `RetWay.ofValue` asks. -/
theorem RetWay.ofValue_slotSum {ε α : Ty} (h : Ty.slotSum ε α = true)
    (hn : (Ty.result ε α).slotN ≤ 2) : RetWay.ofValue (Ty.result ε α) = .words := by
  simp only [Ty.slotSum, Bool.and_eq_true] at h
  simp [RetWay.ofValue, Flat.refWordRet, h.1.1.1, hn]

/-- The convention of a function with parameters of types `params`, all passed by value, and result
type `ret`, read from the types alone. A parameter is a word when `Ty.wordAt` says so and otherwise
the address of a copy that the caller makes, and the result comes back by `RetWay.ofValue`. -/
def SigConv.ofTypes (params : List Ty) (ret : Ty) : SigConv :=
  ⟨(List.range params.length).map fun j => if Ty.wordAt params j then .word else .ref true,
    (List.range params.length).map fun j =>
      if Ty.wordAt params j then 0 else (params.getD j .unit).size,
    RetWay.ofValue ret, ret.size⟩

/-- The convention of a function with parameter modes `modes` and declared result type `ret`, read
from the types and modes alone. It is `RefDef.conv` with `Ty.wordAt` in place of the body's choice
of word parameters. -/
def SigConv.ofModes {params outs : List Ty} (modes : RModes params outs) (ret : Ty) : SigConv :=
  ⟨modes.convKinds (Ty.wordAt params) 0, modes.convSizes (Ty.wordAt params) 0, RetWay.ofRef ret,
    ret.size⟩

/-- The convention that `FnDef.conv` reads from a body is the one the types give, when the body
keeps exactly the parameters that `Ty.wordAt` names in frame slots and returns in words exactly the
results that `RetWay.ofValue` returns in words. The proof rewrites the two body tests by their type
form and splits on the result test. -/
theorem FnDef.conv_ofTypes (f : FnDef) (hp : ∀ j, f.body.wordParam j = Ty.wordAt f.params j)
    (hr : f.body.wordRet = (Flat.refWordRet f.ret || f.ret.size == 0)) :
    f.conv = SigConv.ofTypes f.params f.ret := by
  simp only [FnDef.conv, SigConv.ofTypes, hp, hr, RetWay.ofValue]
  by_cases h : (Flat.refWordRet f.ret || f.ret.size == 0) = true
  · simp only [h, ite_true]
  · simp only [h, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    simp [Nat.pos_of_ne_zero h.2]

/-- The convention that `RefDef.conv` reads from a body is the one the types and modes give, when
the body keeps exactly the parameters that `Ty.wordAt` names in frame slots. -/
theorem RefDef.conv_ofModes (d : RefDef) (hp : ∀ j, d.body.wordParam j = Ty.wordAt d.params j) :
    d.conv = SigConv.ofModes d.modes d.ret := by
  have hfun : d.body.wordParam = Ty.wordAt d.params := funext hp
  simp only [RefDef.conv, SigConv.ofModes, hfun]

/-! ## Bounds over the arguments -/

/-- The magnitude of a value of type `t`, which is the number a scalar's bytes denote and 0 for any
other value. -/
def Ty.mag (t : Ty) (a : t.carrier) : Nat :=
  match t.data.shape with
  | .word _ => natOfBytes (Data.encodeBytes a)
  | _ => 0

/-- The number of elements of a value of type `t`, which is the length of an array or of a row of
cells and 0 for any other type. -/
def Ty.cells (t : Ty) : Nat :=
  match t.data.shape with
  | .array n _ => n
  | .slots n _ => n
  | _ => 0

/-- The magnitude of parameter `i` of an argument environment, 0 past its end. -/
def Env.mag : {ps : List Ty} → Env ps → Nat → Nat
  | _, .nil, _ => 0
  | t :: _, .cons a _, 0 => t.mag a
  | _, .cons _ env, i + 1 => env.mag i

/-- The number of elements of parameter `j` of types `ps`, 0 past their end. -/
def Ty.cellsAt (ps : List Ty) (j : Nat) : Nat := (ps.getD j .unit).cells

namespace CostExp

/-- The value of a bound at the arguments `env` of a call, where `word i` is parameter `i`'s
magnitude and `len j` parameter `j`'s number of elements. -/
def evalArgs {ps : List Ty} (env : Env ps) : CostExp → Nat
  | .const n => n
  | .word i _ => env.mag i
  | .len j _ => Ty.cellsAt ps j
  | .add a b => a.evalArgs env + b.evalArgs env
  | .mul a b => a.evalArgs env * b.evalArgs env

/-- The bound names no argument. -/
def isConst : CostExp → Bool
  | .const _ => true
  | .word _ _ => false
  | .len _ _ => false
  | .add a b => a.isConst && b.isConst
  | .mul a b => a.isConst && b.isConst

/-- The bound is linear in the arguments, because every product in it has a factor that names no
argument. -/
def isLinear : CostExp → Bool
  | .add a b => a.isLinear && b.isLinear
  | .mul a b => (a.isConst || b.isConst) && a.isLinear && b.isLinear
  | _ => true

/-- Bound `tight` is at most bound `loose` at arguments `env`, where `none` is no bound, so every
bound is at most `none` and `none` is at most no bound. -/
def LeAt {ps : List Ty} (env : Env ps) : Option CostExp → Option CostExp → Prop
  | _, none => True
  | some tight, some loose => tight.evalArgs env ≤ loose.evalArgs env
  | none, some _ => False

/-- A bound is at most itself. -/
theorem leAt_refl {ps : List Ty} (env : Env ps) (b : Option CostExp) : LeAt env b b := by
  cases b <;> simp [LeAt]

end CostExp

/-! ## Interfaces -/

/-- The body that the interface of a function declared `inline` carries, so that an importer can
inline its calls: the function's term over its own callee list, with each callee named by its
symbol. This is data. -/
structure InlineBody (params : List Ty) (ret : Ty) where
  /-- the signatures of the functions the body calls -/
  calleeSigs : List FSig
  /-- the symbol of each function the body calls, aligned with `calleeSigs` -/
  callees : List String
  /-- the body, which calls by signature -/
  body : Exp calleeSigs params ret

/-- What an importer knows of one function, without its body unless the function is declared
`inline`. This is a mix: `name`, the types of `fsig`, `conv`, `decl`, `cost`, `stack` and
`inlineBody` are data the compiler computes with, and `fsig.req` and `post` are the contract, which
only proofs read. -/
structure IfaceDecl where
  /-- the symbol that call sites name -/
  name : String
  /-- the parameter types, the result type and the precondition -/
  fsig : FSig
  /-- the postcondition, which relates the arguments and the world at a call to the result and the
  world after it, at every world, so that a caller's obligations after an `exit` may use it too;
  a call from a world that has exited leaves that world unchanged, so a postcondition about
  events holds them under `w.halted = false` -/
  post : Env fsig.params → World → fsig.ret.carrier × World → Prop
  /-- the calling convention, by default the one the types give -/
  conv : SigConv := SigConv.ofTypes fsig.params fsig.ret
  /-- the Lean declaration the function was built from -/
  decl : Mod.Decl
  /-- a bound on the steps of one call over its arguments, or `none` when the interface gives none -/
  cost : Option CostExp := none
  /-- a bound on the bytes of stack one call uses over its arguments, its return address included,
  or `none` when the interface gives none -/
  stack : Option CostExp := none
  /-- the most steps of any one call, which bounds the charge of a call whatever its arguments -/
  ceil : Nat
  /-- the most bytes of stack of any one call, its return address included -/
  stackCeil : Nat
  /-- the body of a function declared `inline`, which an importer inlines at its calls -/
  inlineBody : Option (InlineBody fsig.params fsig.ret) := none

/-- The postconditions of a list of signatures, aligned with it as `FEnv` and `CostEnv` are. This is
proof-only. -/
inductive PostEnv : List FSig → Type 1 where
  | nil : PostEnv []
  | cons {s : FSig} {fnSigs : List FSig} : (Env s.params → World → s.ret.carrier × World → Prop) →
      PostEnv fnSigs → PostEnv (s :: fnSigs)

/-- The postcondition of one member. -/
def PostEnv.get : {s : FSig} → {fnSigs : List FSig} → PostEnv fnSigs → FMem s fnSigs →
    Env s.params → World → s.ret.carrier × World → Prop
  | _, _, .cons q _, .here => q
  | _, _, .cons _ Q, .there m => Q.get m

/-- The signatures of a list of interfaces, in order. -/
def IfaceDecl.sigs (ds : List IfaceDecl) : List FSig := ds.map (·.fsig)

/-- The postconditions of a list of interfaces, aligned with their signatures. -/
def IfaceDecl.posts : (ds : List IfaceDecl) → PostEnv (IfaceDecl.sigs ds)
  | [] => .nil
  | d :: ds => .cons d.post (IfaceDecl.posts ds)

/-- A function environment meets the postconditions `posts` when each member leaves a halted world
unchanged and a call that meets its member's precondition, from any world, meets its member's
postcondition. The postcondition is asked at halted worlds too, because `Exp.safe` asks a caller's
obligations after a call at every world that evaluation reaches, exited ones included. -/
def FEnv.Meets {fnSigs : List FSig} (calleeSems : FEnv fnSigs) (posts : PostEnv fnSigs) : Prop :=
  calleeSems.Halts ∧ ∀ {s : FSig} (m : FMem s fnSigs) (env : Env s.params) (w : World),
    s.req env → posts.get m env w (calleeSems.get m env w)

/-- The exporter's interface `exp` gives everything the importer's interface `imp` assumes: the same
name, types and convention, a precondition that `imp`'s implies, a postcondition that implies
`imp`'s, and bounds at most `imp`'s. The link checks equal names and declaration hashes, and the
proof of a link uses this relation. This is proof-only. -/
structure IfaceDecl.Implies (exp imp : IfaceDecl) : Prop where
  /-- the same symbol -/
  name : exp.name = imp.name
  /-- the same parameter types -/
  params : exp.fsig.params = imp.fsig.params
  /-- the same result type -/
  ret : exp.fsig.ret = imp.fsig.ret
  /-- the same calling convention -/
  conv : exp.conv = imp.conv
  /-- the importer's precondition gives the exporter's -/
  req : ∀ env, imp.fsig.req env → exp.fsig.req (params ▸ env)
  /-- the exporter's postcondition gives the importer's, under the importer's precondition -/
  post : ∀ env w (res : imp.fsig.ret.carrier × World), imp.fsig.req env →
    exp.post (params ▸ env) w (ret ▸ res) → imp.post env w res
  /-- the exporter's cost bound is at most the importer's -/
  cost : ∀ env, imp.fsig.req env → CostExp.LeAt env exp.cost imp.cost
  /-- the exporter's stack bound is at most the importer's -/
  stack : ∀ env, imp.fsig.req env → CostExp.LeAt env exp.stack imp.stack
  /-- the exporter's ceiling is at most the importer's -/
  ceil : exp.ceil ≤ imp.ceil
  /-- the exporter's stack ceiling is at most the importer's -/
  stackCeil : exp.stackCeil ≤ imp.stackCeil

/-- An interface implies itself. -/
theorem IfaceDecl.Implies.refl (d : IfaceDecl) : d.Implies d :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ _ _ h => h, fun env _ => CostExp.leAt_refl env _,
    fun env _ => CostExp.leAt_refl env _, Nat.le_refl _, Nat.le_refl _⟩

/-- The charge for one call of `d` that a caller counts: `d`'s ceiling, and at the arguments `d`'s
cost bound read over them, or the ceiling when `d` gives no bound. -/
def IfaceDecl.callCost (d : IfaceDecl) : CallCost d.fsig.params :=
  ⟨d.ceil, fun env => (d.cost.map (·.evalArgs env)).getD d.ceil⟩

/-! ## Open statements -/

/-- The safety of a body that calls by signature, for every meaning of its callees that meets
their postconditions: from arguments that meet `req`, the body `lexp` over callee signatures
`fnSigs` meets all its obligations. `mp def` does not yet derive this for `f.lexp` from the proof
of `f.safe` with each callee's `post` as a hypothesis. -/
def MpDef.LSafe.Statement {fnSigs : List FSig} {ps : List Ty} {r : Ty} (lexp : Exp fnSigs ps r)
    (req : Env ps → Prop) (posts : PostEnv fnSigs) : Prop :=
  ∀ (oracle : Oracle) (calleeSems : FEnv fnSigs), calleeSems.Meets posts →
    ∀ (env : Env ps) (w : World), req env → lexp.safe oracle calleeSems env w

end Millipede
