module

public import Millipede.Meta.Module
public import Millipede.Compile.Driver
public import Millipede.Object.Emit
public import Millipede.Target.Target
public import Millipede.Link.Program
public import Millipede.Meta.Effect
public meta import Millipede.Meta.Module
public meta import Millipede.Compile.Driver
public meta import Millipede.Object.Emit
public meta import Millipede.Target.Target
public meta import Millipede.Link.Program
public meta import Millipede.Meta.Effect

/-!
# Compiling one module

`mp unit` ends a Millipede module. It compiles the module's own functions for x86-64 Linux, or for
each target that `set_option mp.targets "x86_64-linux aarch64-linux"` lists, once per target, with
`Driver.compileUnit`, against the declarations of the functions they call from other modules, and
publishes the compiled unit: its interface to every module that imports this one, and its object
only to a file that sees the module's private part, a file that is not a module or that imports
it with `import all`. It also defines `M.interface : Core.Interface` for the module `M`.
`mp emit "path.o"` writes the current module's object as an ELF relocatable file, compiling the
unit first when `mp unit` has not run, and `mp emit M "path.o"` writes the object of an imported
module's unit. A program is linked by such a file, which only links: it runs `mp emit` and
`mp build`, while `mp def`, `mp prove`, `mp unit` and `mp program` refuse to run there, because
it sees the bodies of the functions it imports.

The published interface leaves out the declarations of the module's private functions, whose
symbols an object file that `mp emit` writes holds as local ones.

The compile reads nothing of another module but the interface its unit publishes. A function
called from another module must therefore come from a module that ends with `mp unit`, and its
declaration there gives the signature, the declared cost and stack, and, for a function marked
`inline`, the body the inliner substitutes. A module whose functions' theorems are not all proved
is compiled with a warning that names the functions left, and its unit records them, so that a
link of the unit is refused unless it asks for an executable that no theorem covers.
-/

namespace Millipede.Meta

/-- The UTF-8 byte list of `s`, projected without decoding code points so the kernel reduces
prefix checks directly. -/
@[expose]
public def strBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

/-- Whether the string `s` begins with `pref`, compared over UTF-8 bytes so the kernel reduces
it directly. -/
@[expose]
public def hasCharPrefix (pref s : String) : Bool :=
  (strBytes pref).isPrefixOf (strBytes s)

/-- The prefix tested by `List.isPrefixOf` equals taking `p.length` elements of `s`. -/
theorem isPrefixOf_take {α : Type} [DecidableEq α] :
    ∀ {p s : List α}, p.isPrefixOf s = true → s.take p.length = p
  | [], _ => fun _ => rfl
  | _ :: _, [] => fun h => by simp at h
  | _ :: _, _ :: _ => fun h => by
    simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hp⟩
    simp [isPrefixOf_take hp]

/-- Two prefixes that differ within their shared byte length cannot both prefix the same string. -/
public theorem hasCharPrefix_disjoint {p q s : String}
    (disjoint :
      ((strBytes p).take (min (strBytes p).length (strBytes q).length) !=
          (strBytes q).take (min (strBytes p).length (strBytes q).length)) =
        true)
    (hp : hasCharPrefix p s = true) (hq : hasCharPrefix q s = true) : False := by
  have h1 := congrArg (List.take (min (strBytes p).length (strBytes q).length)) (isPrefixOf_take hp)
  have h2 := congrArg (List.take (min (strBytes p).length (strBytes q).length)) (isPrefixOf_take hq)
  rw [List.take_take, Nat.min_eq_left (Nat.min_le_left _ _)] at h1
  rw [List.take_take, Nat.min_eq_left (Nat.min_le_right _ _)] at h2
  simp only [bne_iff_ne, ne_eq] at disjoint
  exact disjoint (h1.symm.trans h2)

/-- Every element of `a` fails `b.contains`, so membership in `a` rules out membership in `b`. -/
public theorem contains_false_of_disjoint {a b : List String} {sym : String}
    (disj : (a.all fun s => !b.contains s) = true) (ha : a.contains sym = true) :
    (!b.contains sym) = true := by
  rw [List.all_eq_true] at disj
  exact disj sym (List.contains_iff_mem.mp ha)

/-- When no element of `pub` has prefix `pref`, any string with prefix `pref` is absent from
`pub`. -/
public theorem not_contains_of_hasCharPrefix {pub : List String} {pref sym : String}
    (nonePref : (pub.all fun s => !hasCharPrefix pref s) = true)
    (hp : hasCharPrefix pref sym = true) : (!pub.contains sym) = true := by
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hmem
  rw [List.all_eq_true] at nonePref
  have hno := nonePref sym (List.contains_iff_mem.mp hmem)
  simp [hp] at hno

/-- When a function's specs agree wherever `specs` gives one and its target specs coincide, it
realises its spec against `specs'` as well. -/
-- readability-allow: binders (fixed mkAppN ABI constructed in proveFnsRealize)
public theorem fnRealizes_of_equiv {f : Core.Fn} {width : Core.Width} {specs specs' : Core.Specs}
    {spec spec' : Core.Spec} (real : f.Realizes width specs spec)
    (sub : ∀ sym sp, specs sym = some sp → specs' sym = some sp) (same : spec' = spec) :
    f.Realizes width specs' spec' := fun env oracle meets => by
  rw [same]
  exact real env oracle (fun sym spec found => meets sym spec (sub sym spec found))

/-- An exclusive slice passed back as an `Arr α n` fits `Ty.slice` when its elements fit. -/
-- readability-allow: binders (tactic apply rule with typeclass instances used in Unit.lean)
public theorem admitsPassed_arr_slice {α : Type} [Data α] [Data.Fits α] {width : Core.Width}
    {exclusive : Bool} {n : Nat} {ty : Core.Ty} (same : Data.ty α = ty) (a : Arr α n) :
    (Core.Ty.slice exclusive ty).admitsPassed width (Data.toVal a) = true := by
  subst same
  simp [Core.Ty.admitsPassed, Data.toVal_arr, List.all_map, Function.comp_def, Data.Fits.fits]

/-- Returning an `Arr α s.len` preserves the element count of the incoming `Slice α`. -/
public theorem length_arr_eq_slice {α : Type} [Data α] (s : Slice α) (a : Arr α s.len) :
    ((s.toList.map Data.toVal).length == (a.toList.map Data.toVal).length) = true := by
  simp [Slice.len]

/-- A window `Window lo₀ hi₀` fits its Core structure type at every word width, because its
bounds lie below `sizeMax < 2^32`. -/
public theorem admits_window {width : Core.Width} {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) :
    (Data.ty (Window lo₀ hi₀)).admits width (Data.toVal w) = true := by
  have := w.inside
  have hloBound : w.lo < 2 ^ 32 := by
    rw [sizeMax_eq] at *
    omega
  have hhiBound : w.hi < 2 ^ 32 := by
    rw [sizeMax_eq] at *
    omega
  have hlo := Effect.lt_pow_bits width (n := w.lo) hloBound
  have hhi := Effect.lt_pow_bits width (n := w.hi) hhiBound
  rw [Data.toVal_window]
  change (decide (w.lo < 2 ^ width.bits) && (decide (w.hi < 2 ^ width.bits) && true)) = true
  rw [decide_eq_true hlo, decide_eq_true hhi]
  rfl

/-- Mirror of `Link.fnSpec` on Core types alone. -/
@[expose]
public def unitFnSpec (contracts : String → Core.Contract) (f : Core.Fn) : Core.Spec :=
  { sig := f.sig, contract := contracts f.name }

/-- Mirror of `Link.extendSpecs` on Core types alone. -/
@[expose]
public def unitExtendSpecs (contracts : String → Core.Contract) (before : Core.Specs)
    (fns : List Core.Fn) : Core.Specs :=
  fns.foldl
    (fun before fn sym => if sym = fn.name then some (unitFnSpec contracts fn) else before sym)
    before

/-- Mirror of `Link.importSpecs` on Core types alone. -/
@[expose]
public def unitImportSpecs (contracts : String → Core.Contract)
    (imports : List (String × Core.Sig)) : Core.Specs := fun sym =>
  (imports.lookup sym).map fun sig => { sig, contract := contracts sym }

/-- Mirror of `Link.calleeSpecs` on Core types alone. -/
@[expose]
public def unitCalleeSpecs (f : Core.Fn) (specs : Core.Specs) : Core.Specs := fun sym =>
  if sym ∈ f.body.callees then specs sym else none

/-- Mirror of `Link.FnsRealize` on Core types alone. -/
@[expose]
public def UnitFnsRealize (width : Core.Width) (contracts : String → Core.Contract) :
    Core.Specs → List Core.Fn → Prop
  | _, [] => True
  | callees, f :: fns =>
    f.Realizes width (unitCalleeSpecs f callees) (unitFnSpec contracts f) ∧
      UnitFnsRealize width contracts (unitExtendSpecs contracts callees [f]) fns

/-- One step of `UnitFnsRealize` from the head function's realization and the tail's. -/
-- readability-allow: binders (fixed mkAppN ABI constructed in proveFnsRealize)
public theorem fnsRealize_cons {width : Core.Width} {contracts : String → Core.Contract}
    {callees : Core.Specs} {f : Core.Fn} {fns : List Core.Fn}
    (head : f.Realizes width (unitCalleeSpecs f callees) (unitFnSpec contracts f))
    (tail : UnitFnsRealize width contracts (unitExtendSpecs contracts callees [f]) fns) :
    UnitFnsRealize width contracts callees (f :: fns) :=
  ⟨head, tail⟩

/-- Extending `before` by `[f]` updates only `f.name`. -/
public theorem extendSpecs_single (contracts : String → Core.Contract) (before : Core.Specs)
    (f : Core.Fn) (sym : String) :
    unitExtendSpecs contracts before [f] sym =
      if sym = f.name then some (unitFnSpec contracts f) else before sym := by
  rfl

/-- Appending `[f]` on the right of `fns` in `unitExtendSpecs` updates `sym = f.name` and falls
back to `unitExtendSpecs contracts before fns` otherwise. -/
public theorem extendSpecs_snoc {contracts : String → Core.Contract} {before : Core.Specs}
    (fns : List Core.Fn) (f : Core.Fn) (sym : String) :
    unitExtendSpecs contracts before (fns ++ [f]) sym =
      if sym = f.name then some (unitFnSpec contracts f)
      else unitExtendSpecs contracts before fns sym := by
  rw [unitExtendSpecs, List.foldl_append]
  rfl

/-- Unfold one entry of `unitImportSpecs` for a concrete `(sym', sig') :: rest` import list. -/
-- readability-allow: binders (fixed mkAppOptM ABI constructed in Unit.lean)
public theorem importSpecs_cons {contracts : String → Core.Contract} {specs : Core.Specs}
    {sym' sym : String} {sig' : Core.Sig} {rest : List (String × Core.Sig)} {spec : Core.Spec}
    (here : specs sym' = some { sig := sig', contract := contracts sym' })
    (later : unitImportSpecs contracts rest sym = some spec → specs sym = some spec)
    (h : unitImportSpecs contracts ((sym', sig') :: rest) sym = some spec) :
    specs sym = some spec := by
  change
    Option.map (fun sig => ({ sig, contract := contracts sym } : Core.Spec))
        (match sym == sym' with
        | true => some sig'
        | false => rest.lookup sym) =
      some spec at h
  cases hbeq : sym == sym' <;> rw [hbeq] at h
  · exact later h
  · have hsym : sym = sym' := eq_of_beq hbeq
    cases h
    subst hsym
    exact here

/-- Look up an import whose symbol is found in `imports` via `List.lookup`. -/
public theorem importSpecs_of_lookup {contracts : String → Core.Contract}
    {imports : List (String × Core.Sig)} {sym : String} {sig : Core.Sig}
    (h : imports.lookup sym = some sig) :
    unitImportSpecs contracts imports sym = some { sig := sig, contract := contracts sym } := by
  show
    Option.map (fun s => ({ sig := s, contract := contracts sym } : Core.Spec))
        (imports.lookup sym) =
      _
  rw [h]
  rfl

/-- Peel one branch off an `ite`-chain spec map `fun s => if s = c then some sp else rest s`. -/
public theorem specs_ite_step {specs' : Core.Specs} {c : String} {sp : Core.Spec}
    {rest : Core.Specs} (here : specs' c = some sp)
    (later : ∀ sym s, rest sym = some s → specs' sym = some s) :
    ∀ sym s, (if sym = c then some sp else rest sym) = some s → specs' sym = some s := by
  intro sym s h
  by_cases heq : sym = c
  · subst heq
    simp only [ite_true, Option.some.injEq] at h
    subst h
    exact here
  · simp only [heq, ite_false] at h
    exact later sym s h

/-- Resolve `unitCalleeSpecs f callees c` when `c ∈ f.body.callees` and `callees c = some sp`. -/
public theorem calleeSpecs_of_mem {f : Core.Fn} {callees : Core.Specs} {c : String} {sp : Core.Spec}
    (mem : c ∈ f.body.callees) (eq : callees c = some sp) :
    unitCalleeSpecs f callees c = some sp := by
  show (if c ∈ f.body.callees then callees c else none) = some sp
  rw [ite_eq_left mem, eq]

/-- Construct a `Core.Spec` equality from signature and contract equalities. -/
public theorem fnSpec_eq_of {sig₁ sig₂ : Core.Sig} {c₁ c₂ : Core.Contract} (hsig : sig₁ = sig₂)
    (hc : c₁ = c₂) :
    ({ sig := sig₁, contract := c₁ } : Core.Spec) = { sig := sig₂, contract := c₂ } := by
  cases hsig
  cases hc
  rfl

/-- Simplify `if a = b then x else y` when `a = b`. -/
public theorem ite_str_pos {α : Type} {a b : String} {x y : α} (h : a = b) :
    (if a = b then x else y) = x :=
  ite_eq_left h

/-- Simplify `if a = b then x else y` when `a ≠ b`. -/
public theorem ite_str_neg {α : Type} {a b : String} {x y : α} (h : a ≠ b) :
    (if a = b then x else y) = y :=
  ite_eq_right h

/-- Pointwise agreement of base spec maps is preserved by `unitExtendSpecs`. -/
theorem extendSpecs_pointwise {contracts : String → Core.Contract} {fns : List Core.Fn}
    {b₁ b₂ : Core.Specs} {sym : String} (h : b₁ sym = b₂ sym) :
    unitExtendSpecs contracts b₁ fns sym = unitExtendSpecs contracts b₂ fns sym := by
  induction fns generalizing b₁ b₂ with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    change
      (if sym = g.name then some (unitFnSpec contracts g) else b₁ sym) =
        (if sym = g.name then some (unitFnSpec contracts g) else b₂ sym)
    by_cases hg : sym = g.name
    · simp [hg]
    · simp [hg, h]

/-- Extending `before` by `f :: fns` skips `f` at `sym` when `sym ≠ f.name`. -/
public theorem extendSpecs_cons_ne {contracts : String → Core.Contract} {before : Core.Specs}
    {f : Core.Fn} {fns : List Core.Fn} {sym : String} (hne : sym ≠ f.name) :
    unitExtendSpecs contracts before (f :: fns) sym = unitExtendSpecs contracts before fns sym :=
  extendSpecs_pointwise (contracts := contracts) (fns := fns) (b₂ := before) (sym := sym)
    (ite_str_neg hne)

/-- Extending `before` by `f :: g :: fns` skips `g` at `sym` when `sym ≠ g.name`. -/
public theorem extendSpecs_cons_eq_step {contracts : String → Core.Contract} {before : Core.Specs}
    {f g : Core.Fn} {fns : List Core.Fn} {sym : String} (hne : sym ≠ g.name) :
    unitExtendSpecs contracts before (f :: g :: fns) sym =
      unitExtendSpecs contracts before (f :: fns) sym :=
  extendSpecs_pointwise (contracts := contracts) (fns := fns) (sym := sym) (ite_str_neg hne)

/-- Extending `before` by `[f]` leaves `sym` unchanged when `sym ≠ f.name`. -/
public theorem extendSpecs_single_ne {contracts : String → Core.Contract} {before : Core.Specs}
    {f : Core.Fn} {sym : String} (hne : sym ≠ f.name) :
    unitExtendSpecs contracts before [f] sym = before sym :=
  ite_str_neg hne

/-- Extending `before` by `[f]` maps `sym` to `some (unitFnSpec contracts f)` when
`sym = f.name`. -/
public theorem extendSpecs_single_eq {contracts : String → Core.Contract} {before : Core.Specs}
    {f : Core.Fn} {sym : String} (heq : sym = f.name) :
    unitExtendSpecs contracts before [f] sym = some (unitFnSpec contracts f) :=
  ite_str_pos heq

/-- A string in `xs` differs from a string absent from `xs`. -/
public theorem ne_of_contains_false {xs : List String} {sym target : String}
    (hmem : xs.contains target = true) (hnot : (!xs.contains sym) = true) : sym ≠ target := by
  intro h
  subst h
  rw [Bool.not_eq_true'] at hnot
  exact Bool.noConfusion (hmem.symm.trans hnot)

/-- A string with prefix `pref` differs from a string without prefix `pref`. -/
public theorem ne_of_hasCharPrefix_false {pref sym target : String}
    (hmem : hasCharPrefix pref target = true) (hnot : (!hasCharPrefix pref sym) = true) :
    sym ≠ target := by
  intro h
  subst h
  rw [Bool.not_eq_true'] at hnot
  exact Bool.noConfusion (hmem.symm.trans hnot)

/-- Transfer `sym ≠ a` across `a = b` to obtain `sym ≠ b`. -/
public theorem ne_of_ne_eq {sym a b : String} (hne : sym ≠ a) (heq : a = b) : sym ≠ b := by
  rw [← heq]
  exact hne

/-- Deduce `¬ a = b` from `b ≠ a` for `ite_str_neg` over `sym = f.name` vs `f.name = sym`. -/
public theorem ne_symm_str {a b : String} (h : a ≠ b) : b ≠ a :=
  h.symm

/-- Construct `UnitFnsRealize` at the empty list. -/
public theorem fnsRealize_nil {width : Core.Width} {contracts : String → Core.Contract}
    {callees : Core.Specs} : UnitFnsRealize width contracts callees [] :=
  trivial

/-- Extending `before` by `[]` is `before`. -/
public theorem extendSpecs_nil (contracts : String → Core.Contract) (before : Core.Specs) :
    unitExtendSpecs contracts before [] = before := by rfl

/-- Unfold `Core.admitsFinalList` at empty lists. -/
public theorem admitsFinalList_nil {width : Core.Width} {vs : List Core.Val} :
    Core.admitsFinalList width [] vs [] = true := by rfl

/-- Unfold `Core.admitsFinalList` across a non-exclusive parameter type. -/
public theorem admitsFinalList_nonMut {width : Core.Width} {ty : Core.Ty} {tys : List Core.Ty}
    {v : Core.Val} {vs fs : List Core.Val} (h : ty.isExclusive = false) :
    Core.admitsFinalList width (ty :: tys) (v :: vs) fs = Core.admitsFinalList width tys vs fs := by
  change (if ty.isExclusive then _ else Core.admitsFinalList width tys vs fs) = _
  rw [h]
  rfl

/-- Unfold `Core.admitsFinalList` across a mutable reference parameter type. -/
public theorem admitsFinalList_ref_true {width : Core.Width} {t : Core.Ty} {tys : List Core.Ty}
    {v f : Core.Val} {vs fs : List Core.Val} :
    Core.admitsFinalList width (.ref true t :: tys) (v :: vs) (f :: fs) =
      (Core.Ty.admits width t f && Core.admitsFinalList width tys vs fs) := by
  show (Core.Ty.admits width t f && true && Core.admitsFinalList width tys vs fs) = _
  rw [Bool.and_true]

/-- Unfold `Core.admitsFinalList` across a mutable slice parameter type encoded via `Data.toVal`. -/
-- readability-allow: binders (tactic rw rule used in Unit.lean)
public theorem admitsFinalList_slice_true {width : Core.Width} {elem : Core.Ty} {tys : List Core.Ty}
    {α : Type} [Data α] {n : Nat} (s : Slice α) (a : Arr α n) {vs fs : List Core.Val} :
    Core.admitsFinalList width (.slice true elem :: tys) (Data.toVal s :: vs) (Data.toVal a :: fs) =
      (Core.Ty.admitsPassed width (.slice true elem) (Data.toVal a) &&
        ((s.toList.map Data.toVal).length == (a.toList.map Data.toVal).length) &&
        Core.admitsFinalList width tys vs fs) := by
  rw [Data.toVal_arr, Data.toVal_slice]
  rfl

/-- Unfold `Core.Sig.admitsResult` without realizing an external equation lemma at `mp unit`. -/
public theorem sig_admitsResult_eq (sig : Core.Sig) (width : Core.Width) (args : List Core.Val)
    (r : Core.CallResult) :
    sig.admitsResult width args r =
      (sig.result.admits width r.result &&
        Core.admitsFinalList width sig.params args r.finals) := by
  rfl

/-- Derive any proposition `P` from `none = some x`. -/
public theorem absurd_none_some {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) :
    P := by cases h

end Millipede.Meta

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

deriving instance ToExpr for Core.LinExpr

deriving instance ToExpr for Core.SizeLin

deriving instance ToExpr for Core.GenericDecl

deriving instance ToExpr for Core.Decl

deriving instance ToExpr for Core.Interface

/-- The name of the default target, x86-64 Linux. -/
def defaultTarget : String :=
  X64.linuxToolchain.name

/-- `set_option mp.targets "aarch64-linux riscv64-linux"` lists the targets that `mp unit` compiles
the module for, each named as `Millipede.toolchainNamed?` names it, once each. The unit of the
first target gives the module's `interface` constant. The default is x86-64 Linux alone. -/
register_option mp.targets : String := {
  defValue := "x86_64-linux"
  descr := "the targets `mp unit` compiles the module for, separated by spaces"
}

/-- `set_option mp.optReport true` makes `mp unit` report, for the first target, what each of the
backend's optimiser passes did to each function, as counts of instructions. -/
register_option mp.optReport : Bool := {
  defValue := false
  descr := "report what the optimiser's passes did to each function at `mp unit`"
}

/-- The names of the targets that `mp.targets` lists, or the name that no target has. -/
def requestedTargetNames (opts : Options) : Except String (List String) :=
  (mp.targets.get opts |>.splitOn " " |>.filter (· != "")).mapM fun name =>
    if (toolchainNamed? name).isSome then .ok name
    else .error s!"`{name}` is not a target; the targets are {toolchains.map (·.name)}"

/-- A compiled unit as a module publishes it: the module's name, the unit's interface, and the
unit's object, which only the private part of the module holds. This is data. -/
structure PublishedUnit where
  /-- the Lean module that compiled the unit -/
  moduleName : Name
  /-- the name of the target the unit was compiled for -/
  target : String := defaultTarget
  /-- the declarations of the module's exports -/
  interface : Core.Interface
  /-- the functions of the module whose theorems are not all proved -/
  unproved : List Name
  /-- the relocatable object, present in the module itself and in a file that only links -/
  object : Option Obj.Object
  /-- the bodies of the module's generic functions, present where the object is -/
  generics : List Core.Fn := []
  /-- the instances each generic function of the module calls, present where the object is -/
  genericCalls : List (String × List Core.Instance) := []
  /-- the instances of generic functions the module calls, present where the object is -/
  instances : List Core.Instance := []
  /-- the C functions the module calls, present where the object is -/
  cImports : List String := []
  /-- the declarations the module was compiled against, present where the object is -/
  imports : List Core.Decl := []
  /-- the symbols of the module's private functions, present where the object is: the interface
  of the public part leaves their declarations out, and an object file holds them as local
  symbols -/
  privateSyms : List String := []
  /-- the public functions imported from other modules that this module's `unit_realizes` requires,
  when the unit bridge was built -/
  sourceImports : List (String × Core.Sig) := []
  deriving Inhabited

/-- The interface `interface` without the declarations of the symbols `hidden`, the module's
private functions, as an importer sees it. -/
def publicInterface (interface : Core.Interface) (hidden : List String) : Core.Interface :=
  { interface with exports := interface.exports.filter (!hidden.contains ·.name) }

/-- The object `obj` with the symbols `hidden`, the module's private functions, made local, as an
object file holds them, so that no other object links to them. The verified link reads the unit's
object, where they are global under their private names, which no other module's compile calls,
because no importer sees their declarations. -/
def localizeSymbols (obj : Obj.Object) (hidden : List String) : Obj.Object :=
  { obj with
    symbols :=
      obj.symbols.map fun sym =>
        if sym.def?.isSome && hidden.contains sym.name then { sym with global := false } else sym }

/-- The symbols of the current module's private functions. -/
def privateSymbols (env : Environment) : List String :=
  (moduleFns env).filter (isPrivateName ·.name) |>.map (·.sym)

/-- The key of the unit of a module for a target: the module's name for the default target, so
that a module compiled for it alone is keyed as before, and the name under the target otherwise. -/
def unitKey (moduleName : Name) (target : String) : Name :=
  if target == defaultTarget then moduleName else moduleName.str target

/-- The extension of published units, by module and target. An importing module sees the interface of each
unit, and only a file that only links sees the object too, so an edit of a body that keeps
the declarations leaves the public part of the module, and so every ordinary importer, as it
was. An importer keeps a unit only from the module that compiled it. -/
initialize unitExt : SimplePersistentEnvExtension PublishedUnit (NameMap PublishedUnit) ←
  registerOwnedExtension
      { addEntryFn := fun m unit => m.insert (unitKey unit.moduleName unit.target) unit
        addImportedFn := fun _ => {}
        exportEntriesFnEx? :=
          some fun _ _ entries =>
            let interfaces : Array PublishedUnit :=
              entries.toArray.map fun unit =>
                { unit with
                  interface := publicInterface unit.interface unit.privateSyms, object := none,
                  generics := [], genericCalls := [], instances := [], cImports := [],
                  imports := [], privateSyms := [] }
            { exported := interfaces, server := interfaces, «private» := entries.toArray } }
      fun _ m unit => unit.moduleName == m

/-- The published unit of the module `moduleName` for a target, the default one unless given, if
one is visible. -/
def findUnit? (env : Environment) (moduleName : Name) (target : String := defaultTarget) :
    Option PublishedUnit :=
  (unitExt.getState env).find? (unitKey moduleName target)

/-- The declaration of the imported function with symbol `sym`, from the interface of the unit of
the module that defines the function, whatever another unit declares under that symbol. -/
def findPublishedDecl? (env : Environment) (sym : String) (target : String := defaultTarget) :
    Option Decl := do
  let (_, info) ←
    (declExt.getState env).toList.find? fun (_, info) => info.extern?.isNone && info.sym == sym
  let idx ← env.getModuleIdxFor? (info.name ++ `sig)
  let unit ← findUnit? env env.header.modules[idx.toNat]!.module target
  Decl.find? unit.interface.exports sym

/-- The declarations of the C functions that the functions in `fns` call, each from the bounds
that its `mp extern c` declares. -/
def cDecls (env : Environment) (fns : List Core.Fn) : List Decl :=
  (fns.flatMap fun fn => Lower.externSites fn.body).eraseDups.filterMap fun (sym, sig) =>
    (findCSym? env sym).map fun c => Driver.cDecl sym sig c.declaredCost? c.declaredStack?

/-- The declarations a module is compiled against: those of the functions that it imports, from
the interfaces of the units of the modules that define them, and those of the C functions that it
and the `inline` bodies of those imports call, from the bounds their `mp extern c` declares. A C
function is trusted to realise its declaration, as an import is. -/
def importDecls (env : Environment) (target : String) (coreModule : Core.Module) :
    Except String (List Decl) := do
  let generics :=
    coreModule.instances.map (·.generic) |>.eraseDups |>.filter fun sym =>
      !coreModule.fns.any (·.name == sym)
  let imported ←
    (coreModule.imports.map (·.1) ++ generics).mapM fun sym =>
        match findPublishedDecl? env sym target with
        | some decl => .ok decl
        | none =>
          .error
            s!"`{sym}` has no published declaration for {target}; the module that \
        defines it ends with `mp unit`, which publishes its interface, and lists {target} in \
        `mp.targets`"
  return imported ++ cDecls env (coreModule.fns ++ imported.filterMap (·.inlineBody))

/-- The current module's functions whose theorems are not all proved. -/
def unprovedFns (env : Environment) : List Name :=
  (moduleFnsWithStatus env).filter (!·.proved) |>.map (·.name)

/-- Compile the current module's own functions for a target against the declarations of the
functions they import for it. -/
def compileCurrentUnitFor (ref : Syntax) (toolchain : Toolchain) : CommandElabM CompiledUnit := do
  let env ← getEnv
  let coreModule ← liftCoreM currentModule
  let imports ←
    match importDecls env toolchain.name coreModule with
    | .ok decls =>
      pure decls
    | .error msg =>
      throwErrorAt ref "the module is refused: {msg}"
  match Driver.compileUnit toolchain imports coreModule with
  | .ok unit =>
    return unit
  | .error msg =>
    throwErrorAt ref "the module is refused ({toolchain.name}): {msg}"

/-- The names of the targets that `mp.targets` lists, at least one. -/
def requestedTargets (ref : Syntax) : CommandElabM (List String) := do
  match requestedTargetNames (← getOptions) with
  | .ok [] =>
    throwErrorAt ref "`mp.targets` lists no target"
  | .ok names =>
    return names
  | .error msg =>
    throwErrorAt ref "{msg}"

/-- Compile the current module's own functions for each requested target, with a warning that
names the functions whose theorems are not all proved. -/
def compileCurrentUnits (ref : Syntax) : CommandElabM (List (String × CompiledUnit)) := do
  let unproved := unprovedFns (← getEnv)
  unless unproved.isEmpty do
    logWarningAt ref
        m!"the theorems of {unproved} are not all proved, so no theorem covers \
      this module's object"
  (← requestedTargets ref).mapM fun name => do
      let some toolchain := toolchainNamed? name
        | throwErrorAt ref "`{name}` is not a target"
      return (name, ← compileCurrentUnitFor ref toolchain)

/-- The current module's unit for a target: the one `mp unit` published, or a fresh compile. -/
def currentUnit (ref : Syntax) (toolchain : Toolchain) : CommandElabM CompiledUnit := do
  let env ← getEnv
  match findUnit? env env.mainModule toolchain.name with
  |
  some
      { interface, object := some object, generics, genericCalls, instances, cImports, imports,
        .. } =>
    return { interface, object, generics, genericCalls, instances, cImports, imports }
  | _ =>
    compileCurrentUnitFor ref toolchain

/-- Log what the optimiser did to each of the current module's functions for a target. -/
def logOptReport (ref : Syntax) (toolchain : Toolchain) : CommandElabM Unit := do
  let coreModule ← liftCoreM currentModule
  let env ← getEnv
  let report : Except String (List String) := do
    Driver.optReport toolchain (← importDecls env toolchain.name coreModule) coreModule
  match report with
  | .ok lines =>
    logInfoAt ref m!"the optimiser ({toolchain.name}):\n{"\n".intercalate lines}"
  | .error msg =>
    logWarningAt ref m!"the optimiser's report failed: {msg}"

/-- `mp unit` compiles the current module and publishes its unit. -/
syntax (name := mpUnit) "mp " &"unit" : command

/-- `mp emit "path.o"` writes the current module's object file, and `mp emit M "path.o"` the
object of the imported module `M`'s unit, which a file that only links sees. -/
syntax (name := mpEmit) "mp " "emit " (ident)? str : command

/-- Add a public theorem whose statement may cite only exported constants and whose proof is
checked by the kernel. -/
def addPublicTheorem (name : Name) (type value : Expr) : TermElabM Unit := do
  withExporting (isExporting := true) do
      addDecl <| .thmDecl { name, levelParams := [], type, value }
  enableRealizationsForConst name

/-- Look up the declaration record of a non-extern Millipede function by its compiled symbol. -/
def findSymDecl? (env : Environment) (sym : String) : Option FnDecl :=
  ((declExt.getState env).toList.find? fun (_, info) => info.extern?.isNone && info.sym == sym).map
    (·.2)

/-- Right-nested conjunction type `p₁ ∧ … ∧ pₙ`, or `True` when empty. -/
def conjType : List Expr → Expr
  | [] => mkConst ``True
  | [p] => p
  | p :: ps => mkApp2 (mkConst ``And) p (conjType ps)

/-- Right-nested conjunction proof matching `conjType`. -/
def conjIntro : List Expr → TermElabM Expr
  | [] => pure (mkConst ``True.intro)
  | [e] => pure e
  | e :: es => do
    mkAppM ``And.intro #[e, ← conjIntro es]

/-- Project all `total` components out of a right-nested conjunction `e` in O(N). -/
def conjProjs (e : Expr) (total : Nat) : TermElabM (Array Expr) := do
  if total == 0 then
    return #[]
  let mut out := Array.mkEmpty total
  let mut cur := e
  for _ in [0:total - 1] do
    out := out.push (← mkAppM ``And.left #[cur])
    cur ← mkAppM ``And.right #[cur]
  return out.push cur

/-- Project the `idx`-th component out of a right-nested conjunction of `total` components. -/
partial def conjProj (e : Expr) (idx total : Nat) : TermElabM Expr := do
  if idx == 0 then
    if total ≤ 1 then
      pure e
    else
      mkAppM ``And.left #[e]
  else
    conjProj (← mkAppM ``And.right #[e]) (idx - 1) (total - 1)

/-- Collect `decl.layout_ty` theorems in `env` for every struct or enum type in `ty`. -/
partial def collectLayoutLemmas (env : Environment) : MTy → List Name
  | .struct head fields =>
    let here := if env.contains (head.decl ++ `layout_ty) then [head.decl ++ `layout_ty] else []
    here ++ fields.flatMap fun (_, t) => collectLayoutLemmas env t
  | .enum head ctors =>
    let here := if env.contains (head.decl ++ `layout_ty) then [head.decl ++ `layout_ty] else []
    here ++ ctors.flatMap fun (_, t?) => t?.map (collectLayoutLemmas env) |>.getD []
  | .arr elem _ | .ref _ elem | .slice _ elem | .final _ elem => collectLayoutLemmas env elem
  | .pair a b | .result a b => collectLayoutLemmas env a ++ collectLayoutLemmas env b
  | _ => []

/-- Non-dependent function arrow `a → b`. -/
def fnArrow (a b : Expr) : Expr :=
  .forallE .anonymous a b .default

/-- Shorthand for `Lean.mkConst` without ambiguity against `Term.mkConst`. -/
abbrev tc (n : Name) (ls : List Level := []) : Expr :=
  Lean.mkConst n ls

/-- Return the right-hand side of an equality proof `e : a = b`. -/
def eqRhsOf (e : Expr) : TermElabM Expr := do
  let ty ← inferType e
  let some (_, _, rhs) := ty.eq? | throwError "eqRhsOf: expected equality proof"
  return rhs

/-- Return the left-hand side of an equality proof `e : a = b`. -/
def eqLhsOf (e : Expr) : TermElabM Expr := do
  let ty ← inferType e
  let some (_, lhs, _) := ty.eq? | throwError "eqLhsOf: expected equality proof"
  return lhs

/-- Build a proof of `lhs = rhs` by kernel reflexivity after checking `.all`-transparency
definitional equality. -/
def kernelEqRefl (lhs rhs : Expr) : TermElabM Expr := do
  unless ← withTransparency .all (isDefEq lhs rhs) do
    throwError "kernelEqRefl: sides are not definitionally equal:\nlhs: {← ppExpr lhs}\nrhs: {← ppExpr rhs}"
  mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs)

/-- Build a proof of a decidable proposition `prop` by `of_decide_eq_true rfl`. -/
def kernelDecideTrue (prop : Expr) : TermElabM Expr := do
  let dec ← synthInstance (← mkAppM ``Decidable #[prop])
  let decEq := mkApp2 (tc ``decide) prop dec
  let hEq ← kernelEqRefl decEq (tc ``Bool.true)
  mkAppM ``of_decide_eq_true #[hEq]

/-- Run `tac` to prove `type`, returning `none` if any goal fails or remains, without leaking
environments or postponed typeclass metavariables. -/
def proveByTacticOpt (type : Expr) (tac : TSyntax `tactic) : TermElabM (Option Expr) := do
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  try
    Core.resetMessageLog
    let result ←
      Term.withoutErrToSorry do
          Term.withSynthesize (postpone := .no) do
              let mvar ← mkFreshExprSyntheticOpaqueMVar type
              let left ← Tactic.run mvar.mvarId! (Tactic.evalTactic tac)
              if !left.isEmpty || (← Core.getMessageLog).hasErrors then
                return none
              return some (← instantiateMVars mvar)
    Core.setMessageLog savedMsgs
    if result.isNone then
      restoreState saved
    return result
  catch _ =>
    restoreState saved
    Core.setMessageLog savedMsgs
    return none

/-- Attempt to prove `∀ width, info.core.Typed width info.specs info.coreSpec` from `info`'s
proved `contract` (and `spec` when pure) using `Data.Fits`, `admits_window`, and slice-length
preservation. Returns `none` when a return or `&mut` type is not covered. -/
def proveFnTyped? (info : LocalFn) : TermElabM (Option Expr) := do
  let env ← getEnv
  unless info.generic.isEmpty && coreStated env info &&
      env.contains (info.name ++ `safe) && env.contains (info.name ++ `contract) do
    return none
  let core := tc (coreName env info.name)
  let specs := tc (info.name ++ `specs)
  let coreSpec := tc (info.name ++ `coreSpec)
  let goalTy ← withLocalDeclD `__mp_w (tc ``Core.Width) fun w =>
    mkForallFVars #[w] (mkApp4 (tc ``Core.Fn.Typed) core w specs coreSpec)
  let layoutNames := (info.result :: info.params.map (·.2) ++ info.finals.map (·.2)).flatMap
    (collectLayoutLemmas env) |>.eraseDups
  let layouts ← layoutNames.toArray.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let contractId := mkCIdent (info.name ++ `contract)
  let coreSpecId := mkCIdent (info.name ++ `coreSpec)
  let sigId := mkCIdent (info.name ++ `sig)
  let unfoldFinalsTac ← `(tactic|
    repeat'
      first
      | rw [Millipede.Meta.admitsFinalList_nil]
      | rw [Millipede.Meta.admitsFinalList_ref_true]
      | rw [Millipede.Meta.admitsFinalList_slice_true]
      | (rw [Millipede.Meta.admitsFinalList_nonMut (by (try simp only [$layouts,*]); rfl)]))
  let dischargeTac ← `(tactic|
    all_goals (
      first
      | (try rw [Millipede.Data.toVal_unit]); exact Millipede.Data.admits_unit
      | exact Millipede.Meta.admits_window _
      | (apply Millipede.Meta.admitsPassed_arr_slice; (try simp only [$layouts,*]);
          (first | done | mp_same_ty))
      | (simp only [Millipede.Data.toVal_arr]; exact Millipede.Meta.length_arr_eq_slice _ _)
      | (apply Millipede.Data.admits_of_fits; (try simp only [$layouts,*]);
          (first | done | mp_same_ty))))
  if info.effectful then
    unless info.hasNormalForm do return none
    let tac ← `(tactic| (
      intro __mp_w __mp_set __mp_r __mp_hm
      rcases __mp_set.requires with ⟨__mp_p, __mp_hargs, __mp_hpre⟩
      obtain ⟨__mp_b, _, __mp_henc, -⟩ :=
        $contractId __mp_w __mp_set __mp_r __mp_hm __mp_p __mp_hargs __mp_hpre
      rcases Prod.mk.inj __mp_henc with ⟨__mp_hres, __mp_hfin⟩
      dsimp only [$coreSpecId:ident, Millipede.Effect.spec, $sigId:ident]
      rw [Millipede.Meta.sig_admitsResult_eq]
      simp only [← __mp_hres, ← __mp_hfin, __mp_hargs]
      $unfoldFinalsTac:tactic
      simp only [Bool.and_eq_true, Bool.and_true, decide_true]
      repeat' apply And.intro
      $dischargeTac:tactic))
    proveByTacticOpt goalTy tac
  else
    unless env.contains (info.name ++ `spec) do return none
    let specId := mkCIdent (info.name ++ `spec)
    let wId := mkIdent `__mp_w
    let setId := mkIdent `__mp_set
    let rId := mkIdent `__mp_r
    let hmId := mkIdent `__mp_hm
    let hargsId := mkIdent `__mp_hargs
    let hpreId := mkIdent `__mp_hpre
    let resId := mkIdent `__mp_res
    let hsomeId := mkIdent `__mp_hsome
    let hresId := mkIdent `__mp_hres
    let xs := (List.range info.params.length).toArray.map fun i => mkIdent (.mkSimple s!"__mp_x{i}")
    let pats ← (xs.push hargsId |>.push hpreId).mapM fun id => `(rcasesPat| $id:ident)
    let rpat : TSyntax `rcasesPat ← `(rcasesPat| ⟨$pats,*⟩)
    let reqTac ← `(tactic| rcases ($setId:ident).requires with $rpat)
    let specApp ← if xs.isEmpty then `($specId) else `($specId $xs*)
    let agreeTerm ← if info.hasEnsures then
        `(($contractId $wId $setId $rId $hmId).1)
      else `($contractId $wId $setId $rId $hmId)
    let agreeApp ← if xs.isEmpty then `($agreeTerm $hargsId $resId $hsomeId)
      else `($agreeTerm $xs* $hargsId $resId $hsomeId)
    let tac ← `(tactic| (
      intro $wId $setId $rId $hmId
      $reqTac:tactic
      obtain ⟨$resId, $hsomeId, -⟩ := Millipede.Triple.option_some $specApp $hpreId
      have $hresId := $agreeApp
      rw [$hresId:term, $hargsId:term]
      dsimp only [$coreSpecId:ident, $sigId:ident]
      rw [Millipede.Meta.sig_admitsResult_eq]
      $unfoldFinalsTac:tactic
      simp only [Bool.and_eq_true, Bool.and_true, decide_true]
      repeat' apply And.intro
      $dischargeTac:tactic))
    proveByTacticOpt goalTy tac

/-- Metadata of the `Sources` bridge declarations generated for a unit. -/
structure UnitBridge where
  /-- the function extending source environments with this unit -/
  extendMeaning : Name
  /-- the function extending spec maps with this unit -/
  extendSpecs : Name
  /-- the function overriding a contract map on this unit's symbols -/
  contracts : Name
  /-- the predicate asserting a contract map matches all functions of this unit -/
  covers : Name
  /-- theorem that `contracts` preserves symbols absent from public exports and private prefix -/
  contractsPreserves : Name
  /-- theorem establishing `Covers` from symbol-wise agreement with `contracts` -/
  coversOf : Name
  /-- theorem projecting public symbols' contracts from `Covers` -/
  coversSelf : Name
  /-- theorem computing `extendSpecs` on public symbols of this unit -/
  extendSpecsSelf : Name
  /-- theorem that `extendSpecs` preserves symbols outside this unit -/
  extendSpecsPreserves : Name
  /-- theorem packaging the private `Core.Module` and its `UnitFnsRealize` proof -/
  unitRealizes : Name
  /-- the imported Millipede signatures required by `unitRealizes` -/
  imports : List (String × Core.Sig)

/-- Prove `sym ≠ info.sym` from `!pubListExpr.contains sym = true` and
`!hasCharPrefix privPrefix sym = true`, where `pubListExpr : List String` is the public export
names expression. -/
def proveSymNeInfo (pubListExpr : Expr) (privPrefix : String) (_sym hNotPub hNotPriv : Expr)
    (info : LocalFn) : TermElabM Expr := do
  let target := mkStrLit info.sym
  if !isPrivateName info.name then
    let hMem ←
      kernelDecideTrue
          (← mkEq (← mkAppM ``List.contains #[pubListExpr, target]) (mkConst ``Bool.true))
    mkAppM ``ne_of_contains_false #[hMem, hNotPub]
  else
    let hMem ←
      kernelDecideTrue
          (← mkEq (← mkAppM ``hasCharPrefix #[mkStrLit privPrefix, target]) (mkConst ``Bool.true))
    mkAppM ``ne_of_hasCharPrefix_false #[hMem, hNotPriv]

/-- Prove `a ≠ b` for concrete `String` literals via kernel decidable inequality. -/
def proveStrNe (a b : Expr) : TermElabM Expr := do
  kernelDecideTrue (mkNot (← mkEq a b))

/-- Build the nested `if sym = sᵢ then cᵢ else … else base` expression. -/
def iteChainExpr (sym base : Expr) : List (String × Expr) → TermElabM Expr
  | [] => pure base
  | (s, c) :: rest => do
    mkAppM ``ite #[← mkEq sym (mkStrLit s), c, ← iteChainExpr sym base rest]

/-- Precompute the suffix expressions of `iteChainExpr sym base items` in O(N). -/
def iteTailsOf (sym base : Expr) (items : List (String × Expr)) : TermElabM (Array Expr) := do
  let arr := items.toArray
  let mut tails := Array.replicate (arr.size + 1) base
  let mut cur := base
  for i in [0:arr.size] do
    let idx := arr.size - 1 - i
    let (s, c) := arr[idx]!
    cur ← mkAppM ``ite #[← mkEq sym (mkStrLit s), c, cur]
    tails := tails.set! idx cur
  return tails

/-- Prove `(if sym = s₀ then c₀ else … else base) = base` given `sym ≠ sᵢ` for each `sᵢ`, in
O(N). -/
def peelIteChain (sym base : Expr) : List (String × Expr × Expr) → TermElabM (Expr × Expr)
  | [] => return (base, ← mkEqRefl base)
  | (s, c, hne) :: rest => do
    let (restLhs, restEq) ← peelIteChain sym base rest
    let sLit := mkStrLit s
    let lhs ← mkAppM ``ite #[← mkEq sym sLit, c, restLhs]
    let step ← mkAppOptM ``ite_str_neg #[none, sym, sLit, c, restLhs, hne]
    return (lhs, ← mkEqTrans step restEq)

/-- Prove `(if sym = s₀ then c₀ else … else base) = hitC` when stopping at index `hitIdx`, using
precomputed suffix expressions `iteTails`. -/
def hitIteChain (sym : Expr) (items : Array (String × Expr)) (iteTails : Array Expr)
    (hitIdx : Nat) : TermElabM Expr := do
  let mut acc : Option (Expr × Expr) := none
  for i in [0:hitIdx + 1] do
    let idx := hitIdx - i
    let (s, c) := items[idx]!
    let sLit := mkStrLit s
    let restExpr := iteTails[idx + 1]!
    match acc with
    | none =>
      let eq ← mkAppOptM ``ite_str_pos #[none, sym, sLit, c, restExpr, ← mkEqRefl sym]
      acc := some (iteTails[idx]!, eq)
    | some (_, tailEq) =>
      let hne ← proveStrNe sym sLit
      let step ← mkAppOptM ``ite_str_neg #[none, sym, sLit, c, restExpr, hne]
      acc := some (iteTails[idx]!, ← mkEqTrans step tailEq)
  match acc with
  | some (_, eq) =>
    return eq
  | none =>
    throwError "hitIteChain: index out of range"

/-- Per-function precomputed expressions and proofs used across `UnitBridge`. This is data. -/
structure UnitFnData where
  /-- local function metadata from the module registry -/
  info : LocalFn
  /-- expression for the function's `Core.Fn` declaration -/
  core : Expr
  /-- expression for the function's `typed_proof` constant -/
  typedProof : Expr
  /-- string literal expression of the function's symbol name -/
  symLit : Expr
  /-- proof that `core.name = symLit` -/
  nameEqStr : Expr
  /-- proof that `core.sig = info.sig` -/
  sigEq : Expr
  /-- singleton list literal `[core]` -/
  singleton : Expr
  deriving Inhabited

/-- Peel `unitExtendSpecs contracts before tailLists[0] sym = before sym` in O(N) using
`extendSpecs_cons_ne` from the front. -/
def peelExtendSpecsPreserves (contracts before sym : Expr) (fnData : Array UnitFnData)
    (tailLists : Array Expr) (nes : Array Expr) : TermElabM Expr := do
  let n := fnData.size
  let mut acc ← mkEqRefl (mkApp before sym)
  -- build from back (`n - 1` down to `0`) so each step rewrites `unitExtendSpecs c before (f :: rest) sym`
  for i in [0:n] do
    let idx := n - 1 - i
    let d := fnData[idx]!
    let symNeName ← mkAppM ``ne_of_ne_eq #[nes[idx]!, ← mkEqSymm d.nameEqStr]
    let step :=
      mkApp6 (tc ``extendSpecs_cons_ne) contracts before d.core tailLists[idx + 1]! sym symNeName
    acc ← mkEqTrans step acc
  return acc

/-- Prove `unitExtendSpecs contracts before tailLists[0] sym = some { sig := sigExpr, contract :=
contracts sym }` for `fnData[hitIdx]` in O(N) without rebuilding list literals. -/
def peelExtendSpecsSelf (contracts before : Expr) (fnData : Array UnitFnData)
    (tailLists : Array Expr) (hitIdx : Nat) (sigEqTarget : Expr) : TermElabM Expr := do
  let dHit := fnData[hitIdx]!
  let sym := dHit.symLit
  let n := fnData.size
  -- 1. Close `[dHit.core]` with `extendSpecs_single_eq`
  let symEqName ← mkEqSymm dHit.nameEqStr
  let mut acc := mkApp5 (tc ``extendSpecs_single_eq) contracts before dHit.core sym symEqName
  -- 2. Peel elements after `hitIdx` (`n - 1` down to `hitIdx + 1`) with `extendSpecs_cons_eq_step`
  let mut curTail := tailLists[n]!
  for i in [hitIdx + 1:n] do
    let idx := hitIdx + 1 + (n - 1 - i)
    let d := fnData[idx]!
    let hne ← proveStrNe sym d.symLit
    let symNeName ← mkAppM ``ne_of_ne_eq #[hne, ← mkEqSymm d.nameEqStr]
    let step :=
      mkApp7 (tc ``extendSpecs_cons_eq_step) contracts before dHit.core d.core curTail sym symNeName
    acc ← mkEqTrans step acc
    curTail := tailLists[idx]!
  -- 3. Peel elements before `hitIdx` (`hitIdx - 1` down to `0`) with `extendSpecs_cons_ne`
  for i in [0:hitIdx] do
    let idx := hitIdx - 1 - i
    let d := fnData[idx]!
    let hne ← proveStrNe sym d.symLit
    let symNeName ← mkAppM ``ne_of_ne_eq #[hne, ← mkEqSymm d.nameEqStr]
    let step :=
      mkApp6 (tc ``extendSpecs_cons_ne) contracts before d.core tailLists[idx + 1]! sym symNeName
    acc ← mkEqTrans step acc
  -- 4. Align `unitFnSpec contracts dHit.core` with `{ sig := sigExpr, contract := contracts sym }`
  let someOptFn := mkApp (tc ``Option.some [.zero]) (tc ``Core.Spec)
  let spEq ← mkAppM ``fnSpec_eq_of #[sigEqTarget, ← mkEqRefl (mkApp contracts sym)]
  let someEq ← mkAppM ``congrArg #[someOptFn, spEq]
  let aligned ← mkEqTrans (← kernelEqRefl (← eqRhsOf acc) (← eqLhsOf someEq)) someEq
  mkEqTrans acc aligned

/-- Peel `specsChain[curIdx] cSym` down to `specsChain[stopIdx] cSym` using `extendSpecs_single_ne`.
-/
def peelSingleChainNe (contracts cSym : Expr) (fnData : Array UnitFnData) (specsChain : Array Expr)
    (curIdx stopIdx : Nat) (baseProof : Expr) : TermElabM Expr := do
  let mut acc := baseProof
  for k in [stopIdx:curIdx] do
    let d := fnData[k]!
    let hne ← proveStrNe cSym d.symLit
    let symNeName ← mkAppM ``ne_of_ne_eq #[hne, ← mkEqSymm d.nameEqStr]
    let step := mkApp5 (tc ``extendSpecs_single_ne) contracts specsChain[k]! d.core cSym symNeName
    acc ← mkEqTrans step acc
  return acc

/-- Prove `∀ sym sp, info.specs sym = some sp → unitCalleeSpecs core callees sym = some sp`
for function `curIdx` of `fnData`, returning `none` if any Millipede callee is missing from
`core.body.callees` or from `fnData[0..curIdx)` ++ `imports`. -/
def proveSubSpecs (contracts importsExpr : Expr) (fnData : Array UnitFnData)
    (specsChain : Array Expr) (fnIndex : Std.HashMap String Nat) (impIndex : Std.HashMap String Nat)
    (curIdx : Nat) (imports : List (String × Core.Sig × FnDecl))
    (hCoversProjs hImpCProjs : Array Expr) : TermElabM (Option Expr) := do
  let env ← getEnv
  let d := fnData[curIdx]!
  let info := d.info
  let core := d.core
  let fnCallees := info.callees.filter fun c => (findFn? env c).all (·.extern?.isNone)
  let calleesMap := specsChain[curIdx]!
  let targetSpecs := mkApp2 (tc ``unitCalleeSpecs) core calleesMap
  let entries ←
    fnCallees.mapM fun cName => do
        let some cDecl := findFn? env cName | return none
        unless info.body.body.callees.contains cDecl.sym do
          return none
        return some cDecl
  let mut steps : Array (FnDecl × Expr) := #[]
  for entry? in entries do
    let some cDecl := entry? | return none
    let cSym := mkStrLit cDecl.sym
    let hMem ←
      kernelDecideTrue
          (←
            mkAppM ``Membership.mem
                #[mkApp (tc ``Core.Exp.callees) (mkApp (tc ``Core.Fn.body) core), cSym])
    let hCallee ←
      if let some j := fnIndex.get? cDecl.sym then
        if j < curIdx then
          let dj := fnData[j]!
          let symEqName ← mkEqSymm dj.nameEqStr
          let hitEq :=
            mkApp5 (tc ``extendSpecs_single_eq) contracts specsChain[j]! dj.core cSym symEqName
          let hcName ← mkEqTrans (← mkCongrArg contracts dj.nameEqStr) hCoversProjs[j]!
          let spEq ← mkAppM ``fnSpec_eq_of #[dj.sigEq, hcName]
          let someOptFn := mkApp (tc ``Option.some [.zero]) (tc ``Core.Spec)
          let someEq ← mkAppM ``congrArg #[someOptFn, spEq]
          let baseProof ←
            mkEqTrans hitEq
                (← mkEqTrans (← kernelEqRefl (← eqRhsOf hitEq) (← eqLhsOf someEq)) someEq)
          peelSingleChainNe contracts cSym fnData specsChain curIdx (j + 1) baseProof
        else
          return none
      else if let some impIdx := impIndex.get? cDecl.sym then
        let (_, impSig, impDecl) := imports[impIdx]!
        let hLookup ←
          kernelEqRefl (← mkAppM ``List.lookup #[cSym, importsExpr])
              (← mkAppM ``Option.some #[toExpr impSig])
        let hImpLookup ←
          mkAppOptM ``importSpecs_of_lookup
              #[some contracts, some importsExpr, some cSym, some (toExpr impSig), some hLookup]
        let cSpecExpr := tc (impDecl.name ++ `coreSpec)
        let sigEq ← kernelEqRefl (toExpr impSig) (mkApp (tc ``Core.Spec.sig) cSpecExpr)
        let spEq ← mkAppM ``fnSpec_eq_of #[sigEq, hImpCProjs[impIdx]!]
        let someEq ← mkAppM ``congrArg #[mkApp (tc ``Option.some [.zero]) (tc ``Core.Spec), spEq]
        let baseProof ←
          mkEqTrans hImpLookup
              (← mkEqTrans (← kernelEqRefl (← eqRhsOf hImpLookup) (← eqLhsOf someEq)) someEq)
        peelSingleChainNe contracts cSym fnData specsChain curIdx 0 baseProof
      else
        return none
    let here ← mkAppM ``calleeSpecs_of_mem #[hMem, hCallee]
    steps := steps.push (cDecl, here)
  let baseVal ←
    withLocalDeclD `__mp_sym (tc ``String) fun sym =>
        withLocalDeclD `__mp_sp (tc ``Core.Spec) fun sp => do
          let noneOpt ← mkAppOptM ``Option.none #[tc ``Core.Spec]
          let someOpt ← mkAppM ``Option.some #[sp]
          withLocalDeclD `__mp_h (← mkEq noneOpt someOpt) fun h => do
              let g ← mkEq (mkApp targetSpecs sym) someOpt
              let absurdBody ←
                mkAppOptM ``absurd_none_some #[some (tc ``Core.Spec), some g, some sp, some h]
              mkLambdaFVars #[sym, sp, h] absurdBody
  let mut accProof := baseVal
  let mut accFun ←
    withLocalDeclD `__mp_sym (tc ``String) fun sym => do
        mkLambdaFVars #[sym] (← mkAppOptM ``Option.none #[tc ``Core.Spec])
  for i in [0:steps.size] do
    let (cDecl, here) := steps[steps.size - 1 - i]!
    let cSym := mkStrLit cDecl.sym
    let cSpecExpr := tc (cDecl.name ++ `coreSpec)
    accProof ←
      mkAppOptM ``specs_ite_step
          #[some targetSpecs, some cSym, some cSpecExpr, some accFun, some here, some accProof]
    accFun ←
      withLocalDeclD `__mp_sym (tc ``String) fun sym => do
          mkLambdaFVars #[sym]
              (←
                mkAppM ``ite
                    #[← mkEq sym cSym, ← mkAppM ``Option.some #[cSpecExpr],
                      (mkApp accFun sym).headBeta])
  let goalTy ←
    withLocalDeclD `__mp_sym (tc ``String) fun sym =>
        withLocalDeclD `__mp_sp (tc ``Core.Spec) fun sp => do
          let lhs ← mkEq (mkApp (tc (info.name ++ `specs)) sym) (← mkAppM ``Option.some #[sp])
          let rhs ← mkEq (mkApp targetSpecs sym) (← mkAppM ``Option.some #[sp])
          mkForallFVars #[sym, sp] (fnArrow lhs rhs)
  unless ← withTransparency .all (isDefEq (← inferType accProof) goalTy) do
    return none
  return some (← mkExpectedTypeHint accProof goalTy)

/-- Prove `UnitFnsRealize width contracts specsChain[curIdx] tailLists[curIdx]` in O(N + E)
without rebuilding list literals or re-checking `UnitFnsRealize` at `.all` transparency. -/
partial def proveFnsRealize (width contracts impSpecsExpr importsExpr : Expr)
    (fnData : Array UnitFnData) (tailLists specsChain : Array Expr)
    (fnIndex impIndex : Std.HashMap String Nat) (curIdx : Nat)
    (imports : List (String × Core.Sig × FnDecl)) (hCoversProjs hImpCProjs : Array Expr) :
    TermElabM (Option Expr) := do
  if curIdx == fnData.size then
    return some (mkApp3 (tc ``fnsRealize_nil) width contracts specsChain[curIdx]!)
  let d := fnData[curIdx]!
  let info := d.info
  let core := d.core
  let some sub ←
    proveSubSpecs contracts importsExpr fnData specsChain fnIndex impIndex curIdx imports
        hCoversProjs hImpCProjs | return none
  let coreSpecExpr := tc (info.name ++ `coreSpec)
  let realOrig :=
    mkAppN (tc ``Core.Fn.realizes_of)
      #[core, width, tc (info.name ++ `specs), coreSpecExpr, mkApp (tc (info.name ++ `safe)) width,
        mkApp (tc (info.name ++ `contract)) width, mkApp d.typedProof width]
  let callees := specsChain[curIdx]!
  let targetSpecs := mkApp2 (tc ``unitCalleeSpecs) core callees
  let hcName ← mkEqTrans (← mkCongrArg contracts d.nameEqStr) hCoversProjs[curIdx]!
  let targetSpec := mkApp2 (tc ``unitFnSpec) contracts core
  let sameSpec ← mkAppM ``fnSpec_eq_of #[d.sigEq, hcName]
  let sameAligned ← mkEqTrans (← kernelEqRefl targetSpec (← eqLhsOf sameSpec)) sameSpec
  let headReal :=
    mkAppN (tc ``fnRealizes_of_equiv)
      #[core, width, tc (info.name ++ `specs), targetSpecs, coreSpecExpr, targetSpec, realOrig, sub,
        sameAligned]
  let some tailReal ←
    proveFnsRealize width contracts impSpecsExpr importsExpr fnData tailLists specsChain fnIndex
        impIndex (curIdx + 1) imports hCoversProjs hImpCProjs | return none
  return some
      (mkAppN (tc ``fnsRealize_cons)
        #[width, contracts, callees, core, tailLists[curIdx + 1]!, headReal, tailReal])

/-- Shared precomputed context for emitting `UnitBridge` declarations under `prefixName`. -/
structure UnitBridgeCtx where
  /-- Module prefix for generated declarations. -/
  prefixName : Name
  /-- Expression for the module's exported symbol list. -/
  ifaceExportsExpr : Expr
  /-- Private symbol prefix for this module. -/
  privPrefix : String
  /-- Concrete local functions in the module. -/
  fns : List LocalFn
  /-- Precomputed per-function data and typed proofs. -/
  fnDataArr : Array UnitFnData
  /-- Map from function symbol to index in `fnDataArr`. -/
  fnIndex : Std.HashMap String Nat
  /-- Imported `(symbol, sig, decl)` triples in module order. -/
  imports : List (String × Core.Sig × FnDecl)
  /-- Map from imported symbol to index in `imports`. -/
  impIndex : Std.HashMap String Nat
  /-- Precomputed suffix list expressions `tailLists[i]` for `fnDataArr[i..]`. -/
  tailLists : Array Expr
  /-- Reflected expression of `coreModule.imports`. -/
  importsExpr : Expr
  /-- Private name of the emitted `Core.Module` definition. -/
  mModName : Name
  /-- Constant expression `tc mModName`. -/
  mMod : Expr
  /-- Name of `extendMeaning`. -/
  extMeaningName : Name
  /-- Name of `extendSpecs`. -/
  extSpecsName : Name
  /-- Name of `contracts`. -/
  contractsName : Name
  /-- Name of `Covers`. -/
  coversName : Name
  /-- `(sym, coreSpec.contract)` pairs for building `contracts`. -/
  contractsItems : List (String × Expr)
  /-- Public functions paired with their index in `fnDataArr`. -/
  pubInfos : List (LocalFn × Nat)

def UnitBridgeCtx.containsExpr (ctx : UnitBridgeCtx) (sym : Expr) : TermElabM Expr :=
  mkAppM ``List.contains #[ctx.ifaceExportsExpr, sym]

def UnitBridgeCtx.hasPrefExpr (ctx : UnitBridgeCtx) (sym : Expr) : TermElabM Expr :=
  mkAppM ``hasCharPrefix #[mkStrLit ctx.privPrefix, sym]

def UnitBridgeCtx.notContainsTrue (ctx : UnitBridgeCtx) (sym : Expr) : TermElabM Expr := do
  mkEq (mkApp (tc ``Bool.not) (← ctx.containsExpr sym)) (tc ``Bool.true)

def UnitBridgeCtx.notHasPrefTrue (ctx : UnitBridgeCtx) (sym : Expr) : TermElabM Expr := do
  mkEq (mkApp (tc ``Bool.not) (← ctx.hasPrefExpr sym)) (tc ``Bool.true)

def unitWidthTy : Expr :=
  tc ``Core.Width

def unitEnvFnTy : Expr :=
  fnArrow (tc ``Millipede.Oracle) (tc ``Core.Env)

def unitContractMapTy : Expr :=
  fnArrow (tc ``String) (tc ``Core.Contract)

/-- Validate preconditions and precompute `UnitBridgeCtx`, returning `none` if any function or
import cannot be realized cleanly or any target name is already taken. -/
def prepareUnitBridgeCtx? (prefixName : Name) (ifaceExportsExpr : Expr) (coreModule : Core.Module)
    (fns : List LocalFn) (privPrefix : String) : TermElabM (Option UnitBridgeCtx) := do
  let env ← getEnv
  unless (unprovedFns env).isEmpty && fns.all (·.generic.isEmpty) && coreModule.instances.isEmpty do
    return none
  let mut fnDataArr : Array UnitFnData := #[]
  let mut fnIndex : Std.HashMap String Nat := {}
  for (info, idx) in fns.zipIdx do
    if isPrivateName info.name && !info.sym.startsWith privPrefix then
      return none
    let some typedProof ← proveFnTyped? info | return none
    let core := tc (coreName env info.name)
    let symLit := mkStrLit info.sym
    let nameEqStr ← kernelEqRefl (mkApp (tc ``Core.Fn.name) core) symLit
    let coreSpecExpr := tc (info.name ++ `coreSpec)
    let sigEq ←
      kernelEqRefl (mkApp (tc ``Core.Fn.sig) core) (mkApp (tc ``Core.Spec.sig) coreSpecExpr)
    let singleton ← mkListLit (tc ``Core.Fn) [core]
    fnIndex := fnIndex.insert info.sym idx
    fnDataArr := fnDataArr.push { info, core, typedProof, symLit, nameEqStr, sigEq, singleton }
  let mut imports : List (String × Core.Sig × FnDecl) := []
  let mut impIndex : Std.HashMap String Nat := {}
  for (impSym, impSig) in coreModule.imports do
    let some impDecl := findSymDecl? env impSym | return none
    unless
      impDecl.generic.isEmpty && impDecl.sig == impSig &&
        env.contains (impDecl.name ++ `coreSpec) do
      return none
    impIndex := impIndex.insert impSym imports.length
    imports := imports ++ [(impSym, impSig, impDecl)]
  let names : List Name :=
    [prefixName ++ `coreModule, prefixName ++ `extendMeaning, prefixName ++ `extendSpecs,
      prefixName ++ `contracts, prefixName ++ `Covers, prefixName ++ `contracts_preserves,
      prefixName ++ `covers_of, prefixName ++ `covers_self, prefixName ++ `extendSpecs_self,
      prefixName ++ `extendSpecs_preserves, prefixName ++ `unit_realizes]
  unless names.all (!env.contains ·) do
    return none
  let n := fnDataArr.size
  let nilCoreList ← mkListLit (tc ``Core.Fn) []
  let mut tailLists := Array.replicate (n + 1) nilCoreList
  for i in [0:n] do
    let idx := n - 1 - i
    let cons :=
      mkApp3 (tc ``List.cons [.zero]) (tc ``Core.Fn) fnDataArr[idx]!.core tailLists[idx + 1]!
    tailLists := tailLists.set! idx cons
  let mModName := mkPrivateName env (prefixName ++ `coreModule)
  let contractsItems :=
    fns.map fun info => (info.sym, mkApp (tc ``Core.Spec.contract) (tc (info.name ++ `coreSpec)))
  let pubInfos := fns.zipIdx.filter fun (info, _) => !isPrivateName info.name
  return some
      { prefixName, ifaceExportsExpr, privPrefix, fns, fnDataArr, fnIndex, imports, impIndex,
        tailLists, importsExpr := toExpr coreModule.imports, mModName, mMod := tc mModName,
        extMeaningName := prefixName ++ `extendMeaning, extSpecsName := prefixName ++ `extendSpecs,
        contractsName := prefixName ++ `contracts, coversName := prefixName ++ `Covers,
        contractsItems, pubInfos }

/-- Emit `coreModule`, `extendMeaning`, `extendSpecs`, `contracts`, and `Covers` (all
`expose := false`). -/
def emitUnitBridgeDefs (ctx : UnitBridgeCtx) (coreModule : Core.Module) : TermElabM Unit := do
  let mModVal :=
    mkApp4 (tc ``Core.Module.mk) (mkStrLit coreModule.name) ctx.tailLists[0]! ctx.importsExpr
      (toExpr coreModule.instances)
  addStatement ctx.mModName (tc ``Core.Module) mModVal (expose := false) (noncomputable_ := true)
  let extMeaningTy := fnArrow unitWidthTy (fnArrow unitEnvFnTy unitEnvFnTy)
  let extMeaningVal ←
    withLocalDeclD `__mp_w unitWidthTy fun w =>
        withLocalDeclD `__mp_before unitEnvFnTy fun before =>
          withLocalDeclD `__mp_o (tc ``Millipede.Oracle) fun o => do
            mkLambdaFVars #[w, before, o]
                (mkApp4 (tc ``Link.moduleEnv) w o (mkApp before o) ctx.mMod)
  addStatement ctx.extMeaningName extMeaningTy extMeaningVal (expose := false) (noncomputable_ :=
      true)
  let extSpecsTy := fnArrow unitContractMapTy (fnArrow (tc ``Core.Specs) (tc ``Core.Specs))
  let extSpecsVal ←
    withLocalDeclD `__mp_c unitContractMapTy fun c =>
        withLocalDeclD `__mp_b (tc ``Core.Specs) fun b => do
          mkLambdaFVars #[c, b]
              (mkApp3 (tc ``unitExtendSpecs) c b (mkApp (tc ``Core.Module.fns) ctx.mMod))
  addStatement ctx.extSpecsName extSpecsTy extSpecsVal (expose := false) (noncomputable_ := true)
  let contractsTy := fnArrow unitContractMapTy unitContractMapTy
  let contractsVal ←
    withLocalDeclD `__mp_rest unitContractMapTy fun rest =>
        withLocalDeclD `__mp_sym (tc ``String) fun sym => do
          mkLambdaFVars #[rest, sym] (← iteChainExpr sym (mkApp rest sym) ctx.contractsItems)
  addStatement ctx.contractsName contractsTy contractsVal (expose := false) (noncomputable_ := true)
  let coversTy := fnArrow unitContractMapTy (mkSort .zero)
  let coversVal ←
    withLocalDeclD `__mp_c unitContractMapTy fun c => do
        let eqs ←
          ctx.fns.mapM fun info =>
              mkEq (mkApp c (mkStrLit info.sym))
                (mkApp (tc ``Core.Spec.contract) (tc (info.name ++ `coreSpec)))
        mkLambdaFVars #[c] (conjType eqs)
  addStatement ctx.coversName coversTy coversVal (expose := false) (noncomputable_ := true)

/-- Emit the public `contracts_preserves` theorem and return its name. -/
def emitContractsPreserves (ctx : UnitBridgeCtx) : TermElabM Name := do
  let contractsPresName := ctx.prefixName ++ `contracts_preserves
  let contractsPresTy ←
    withLocalDeclD `__mp_rest unitContractMapTy fun rest =>
        withLocalDeclD `__mp_sym (tc ``String) fun sym => do
          let h1 ← ctx.notContainsTrue sym
          let h2 ← ctx.notHasPrefTrue sym
          let eq ← mkEq (mkApp2 (tc ctx.contractsName) rest sym) (mkApp rest sym)
          mkForallFVars #[rest, sym] (fnArrow h1 (fnArrow h2 eq))
  let contractsPresVal ←
    withLocalDeclD `__mp_rest unitContractMapTy fun rest =>
        withLocalDeclD `__mp_sym (tc ``String) fun sym => do
          let h1Ty ← ctx.notContainsTrue sym
          let h2Ty ← ctx.notHasPrefTrue sym
          withLocalDeclD `__mp_np h1Ty fun hNotPub =>
              withLocalDeclD `__mp_npriv h2Ty fun hNotPriv => do
                let nes ←
                  ctx.fns.mapM fun info => do
                      let hne ←
                        proveSymNeInfo ctx.ifaceExportsExpr ctx.privPrefix sym hNotPub hNotPriv info
                      pure
                          (info.sym, mkApp (tc ``Core.Spec.contract) (tc (info.name ++ `coreSpec)),
                            hne)
                let (_, peel) ← peelIteChain sym (mkApp rest sym) nes
                let lhs := mkApp2 (tc ctx.contractsName) rest sym
                let body ← mkEqTrans (← kernelEqRefl lhs (← eqLhsOf peel)) peel
                mkLambdaFVars #[rest, sym, hNotPub, hNotPriv] body
  addPublicTheorem contractsPresName contractsPresTy contractsPresVal
  return contractsPresName

/-- Emit the public `covers_of` theorem and return its name. -/
def emitCoversOf (ctx : UnitBridgeCtx) : TermElabM Name := do
  let coversOfName := ctx.prefixName ++ `covers_of
  let contractsItemsArr := ctx.contractsItems.toArray
  let mkAgreeTy (c rest : Expr) : TermElabM Expr :=
    withLocalDeclD `__mp_sym (tc ``String) fun sym => do
      let hDisj :=
        mkOr (← mkEq (← ctx.containsExpr sym) (tc ``Bool.true))
          (← mkEq (← ctx.hasPrefExpr sym) (tc ``Bool.true))
      let eq ← mkEq (mkApp c sym) (mkApp2 (tc ctx.contractsName) rest sym)
      mkForallFVars #[sym] (fnArrow hDisj eq)
  let coversOfTy ←
    withLocalDeclD `__mp_c unitContractMapTy fun c =>
        withLocalDeclD `__mp_rest unitContractMapTy fun rest => do
          mkForallFVars #[c, rest] (fnArrow (← mkAgreeTy c rest) (mkApp (tc ctx.coversName) c))
  let coversOfVal ←
    withLocalDeclD `__mp_c unitContractMapTy fun c =>
        withLocalDeclD `__mp_rest unitContractMapTy fun rest => do
          withLocalDeclD `__mp_h (← mkAgreeTy c rest) fun hAgree => do
              let eqs ←
                (ctx.fns.zipIdx).mapM fun (info, idx) => do
                    let sLit := ctx.fnDataArr[idx]!.symLit
                    let lhsDisj ← mkEq (← ctx.containsExpr sLit) (tc ``Bool.true)
                    let rhsDisj ← mkEq (← ctx.hasPrefExpr sLit) (tc ``Bool.true)
                    let hIn ←
                      if !isPrivateName info.name then
                        pure <| mkApp3 (tc ``Or.inl) lhsDisj rhsDisj (← kernelDecideTrue lhsDisj)
                      else
                        pure <| mkApp3 (tc ``Or.inr) lhsDisj rhsDisj (← kernelDecideTrue rhsDisj)
                    let h1 := mkApp2 hAgree sLit hIn
                    let iteTails ← iteTailsOf sLit (mkApp rest sLit) ctx.contractsItems
                    let hHit ← hitIteChain sLit contractsItemsArr iteTails idx
                    let h2 ←
                      mkEqTrans
                          (←
                            kernelEqRefl (mkApp2 (tc ctx.contractsName) rest sLit) (← eqLhsOf hHit))
                          hHit
                    mkEqTrans h1 h2
              let packed ← conjIntro eqs
              let body ←
                mkAppM ``Eq.mp
                    #[←
                        mkEqSymm
                            (← kernelEqRefl (mkApp (tc ctx.coversName) c) (← inferType packed)),
                      packed]
              mkLambdaFVars #[c, rest, hAgree] body
  addPublicTheorem coversOfName coversOfTy coversOfVal
  return coversOfName

/-- Emit the public `covers_self` theorem and return its name. -/
def emitCoversSelf (ctx : UnitBridgeCtx) : TermElabM Name := do
  let coversSelfName := ctx.prefixName ++ `covers_self
  let coversSelfTy ←
    withLocalDeclD `__mp_c unitContractMapTy fun c => do
        let pubEqs ←
          ctx.pubInfos.mapM fun (info, _) =>
              mkEq (mkApp c (mkStrLit info.sym))
                (mkApp (tc ``Core.Spec.contract) (tc (info.name ++ `coreSpec)))
        mkForallFVars #[c] (fnArrow (mkApp (tc ctx.coversName) c) (conjType pubEqs))
  let coversSelfVal ←
    withLocalDeclD `__mp_c unitContractMapTy fun c =>
        withLocalDeclD `__mp_h (mkApp (tc ctx.coversName) c) fun hCov => do
          let hCovProjs ← conjProjs hCov ctx.fns.length
          let projs := ctx.pubInfos.map fun (_, idx) => hCovProjs[idx]!
          mkLambdaFVars #[c, hCov] (← conjIntro projs)
  addPublicTheorem coversSelfName coversSelfTy coversSelfVal
  return coversSelfName

/-- Emit the public `extendSpecs_self` theorem and return its name. -/
def emitExtendSpecsSelf (ctx : UnitBridgeCtx) : TermElabM Name := do
  let pubSigEqs ←
    ctx.pubInfos.mapM fun (info, idx) => do
        let d := ctx.fnDataArr[idx]!
        kernelEqRefl (mkApp (tc ``Core.Fn.sig) d.core) (tc (info.name ++ `sig))
  let extSpecsSelfName := ctx.prefixName ++ `extendSpecs_self
  let extSpecsSelfTy ←
    withLocalDeclD `__mp_c unitContractMapTy fun c =>
        withLocalDeclD `__mp_b (tc ``Core.Specs) fun b => do
          let pubEqs ←
            ctx.pubInfos.mapM fun (info, _) => do
                let lhs := mkApp3 (tc ctx.extSpecsName) c b (mkStrLit info.sym)
                let sp :=
                  mkApp2 (tc ``Core.Spec.mk) (tc (info.name ++ `sig)) (mkApp c (mkStrLit info.sym))
                mkEq lhs (← mkAppM ``Option.some #[sp])
          mkForallFVars #[c, b] (conjType pubEqs)
  let extSpecsSelfVal ←
    withLocalDeclD `__mp_c unitContractMapTy fun c =>
        withLocalDeclD `__mp_b (tc ``Core.Specs) fun b => do
          let eqs ←
            (ctx.pubInfos.zip pubSigEqs).mapM fun ((_, idx), sigEqTarget) => do
                let sLit := ctx.fnDataArr[idx]!.symLit
                let peelTop ← peelExtendSpecsSelf c b ctx.fnDataArr ctx.tailLists idx sigEqTarget
                let lhs := mkApp3 (tc ctx.extSpecsName) c b sLit
                let aligned ← kernelEqRefl lhs (← eqLhsOf peelTop)
                mkEqTrans aligned peelTop
          mkLambdaFVars #[c, b] (← conjIntro eqs)
  addPublicTheorem extSpecsSelfName extSpecsSelfTy extSpecsSelfVal
  return extSpecsSelfName

/-- Emit the public `extendSpecs_preserves` theorem and return its name. -/
def emitExtendSpecsPreserves (ctx : UnitBridgeCtx) : TermElabM Name := do
  let extSpecsPresName := ctx.prefixName ++ `extendSpecs_preserves
  let extSpecsPresTy ←
    withLocalDeclD `__mp_c unitContractMapTy fun c =>
        withLocalDeclD `__mp_b (tc ``Core.Specs) fun b =>
          withLocalDeclD `__mp_sym (tc ``String) fun sym => do
            let h1 ← ctx.notContainsTrue sym
            let h2 ← ctx.notHasPrefTrue sym
            let eq ← mkEq (mkApp3 (tc ctx.extSpecsName) c b sym) (mkApp b sym)
            mkForallFVars #[c, b, sym] (fnArrow h1 (fnArrow h2 eq))
  let extSpecsPresVal ←
    withLocalDeclD `__mp_c unitContractMapTy fun c =>
        withLocalDeclD `__mp_b (tc ``Core.Specs) fun b =>
          withLocalDeclD `__mp_sym (tc ``String) fun sym => do
            let h1Ty ← ctx.notContainsTrue sym
            let h2Ty ← ctx.notHasPrefTrue sym
            withLocalDeclD `__mp_np h1Ty fun hNotPub =>
                withLocalDeclD `__mp_npriv h2Ty fun hNotPriv => do
                  let nes ←
                    ctx.fns.mapM
                        (proveSymNeInfo ctx.ifaceExportsExpr ctx.privPrefix sym hNotPub hNotPriv)
                  let peel ←
                    peelExtendSpecsPreserves c b sym ctx.fnDataArr ctx.tailLists nes.toArray
                  let lhs := mkApp3 (tc ctx.extSpecsName) c b sym
                  mkLambdaFVars #[c, b, sym, hNotPub, hNotPriv]
                      (← mkEqTrans (← kernelEqRefl lhs (← eqLhsOf peel)) peel)
  addPublicTheorem extSpecsPresName extSpecsPresTy extSpecsPresVal
  return extSpecsPresName

/-- Build the existential predicate `fun mod => ...` for `unit_realizes`. -/
def mkUnitRealizesExPred (ctx : UnitBridgeCtx) (w c m specs : Expr) : TermElabM Expr :=
  withLocalDeclD `__mp_mod (tc ``Core.Module) fun mod => do
    let eqMTy ←
      mkEq (mkApp2 (tc ctx.extMeaningName) w m)
          (←
            withLocalDeclD `__mp_o (tc ``Millipede.Oracle) fun o =>
                mkLambdaFVars #[o] (mkApp4 (tc ``Link.moduleEnv) w o (mkApp m o) mod))
    let eqSTy ←
      mkEq (mkApp2 (tc ctx.extSpecsName) c specs)
          (mkApp3 (tc ``unitExtendSpecs) c specs (mkApp (tc ``Core.Module.fns) mod))
    let impTy ←
      withLocalDeclD `__mp_sym (tc ``String) fun sym =>
          withLocalDeclD `__mp_sp (tc ``Core.Spec) fun sp => do
            mkForallFVars #[sym, sp]
                (fnArrow
                  (←
                    mkEq
                        (mkApp3 (tc ``unitImportSpecs) c (mkApp (tc ``Core.Module.imports) mod) sym)
                        (← mkAppM ``Option.some #[sp]))
                  (← mkEq (mkApp specs sym) (← mkAppM ``Option.some #[sp])))
    let fnsTy :=
      mkApp4 (tc ``UnitFnsRealize) w c
        (mkApp2 (tc ``unitImportSpecs) c (mkApp (tc ``Core.Module.imports) mod))
        (mkApp (tc ``Core.Module.fns) mod)
    mkLambdaFVars #[mod] (conjType [eqMTy, eqSTy, impTy, fnsTy])

/-- Prove `∀ sym sp, unitImportSpecs c mMod.imports sym = some sp → specs sym = some sp`. -/
def proveImportsResolve (ctx : UnitBridgeCtx) (c specs : Expr) (hImpSpProjs : Array Expr) :
    TermElabM Expr := do
  let impPairTy := mkApp2 (tc ``Prod [.zero, .zero]) (tc ``String) (tc ``Core.Sig)
  let importsListExpr := mkApp (tc ``Core.Module.imports) ctx.mMod
  let mut restExpr ← mkListLit impPairTy []
  let mut accImp ←
    withLocalDeclD `__mp_sym (tc ``String) fun sym =>
        withLocalDeclD `__mp_sp (tc ``Core.Spec) fun sp => do
          let lhs ←
            mkEq (mkApp3 (tc ``unitImportSpecs) c restExpr sym) (← mkAppM ``Option.some #[sp])
          withLocalDeclD `__mp_h lhs fun h => do
              let g ← mkEq (mkApp specs sym) (← mkAppM ``Option.some #[sp])
              let noneOpt ← mkAppOptM ``Option.none #[tc ``Core.Spec]
              let someOpt ← mkAppM ``Option.some #[sp]
              let hCast ← mkAppM ``Eq.mp #[← kernelEqRefl lhs (← mkEq noneOpt someOpt), h]
              let noConf ←
                mkAppOptM ``absurd_none_some #[some (tc ``Core.Spec), some g, some sp, some hCast]
              mkLambdaFVars #[sym, sp, h] noConf
  for ((impSym, impSig, _), idx) in (ctx.imports.zipIdx).reverse do
    let here := hImpSpProjs[idx]!
    let newList := mkApp3 (tc ``List.cons [.zero]) impPairTy (toExpr (impSym, impSig)) restExpr
    let stepProof ←
      withLocalDeclD `__mp_sym (tc ``String) fun sym =>
          withLocalDeclD `__mp_sp (tc ``Core.Spec) fun sp => do
            let lhsExpr := mkApp3 (tc ``unitImportSpecs) c newList sym
            let hTy ← mkEq lhsExpr (← mkAppM ``Option.some #[sp])
            withLocalDeclD `__mp_h hTy fun h => do
                let body ←
                  mkAppOptM ``importSpecs_cons
                      #[some c, some specs, some (mkStrLit impSym), some sym, some (toExpr impSig),
                        some restExpr, some sp, some here, some (mkApp2 accImp sym sp), some h]
                mkLambdaFVars #[sym, sp, h] body
    accImp := stepProof
    restExpr := newList
  let impGoalTy ←
    withLocalDeclD `__mp_sym (tc ``String) fun sym =>
        withLocalDeclD `__mp_sp (tc ``Core.Spec) fun sp => do
          let lhs ←
            mkEq (mkApp3 (tc ``unitImportSpecs) c importsListExpr sym)
                (← mkAppM ``Option.some #[sp])
          let rhs ← mkEq (mkApp specs sym) (← mkAppM ``Option.some #[sp])
          mkForallFVars #[sym, sp] (fnArrow lhs rhs)
  let impAlign ← kernelEqRefl (← inferType accImp) impGoalTy
  mkAppM ``Eq.mp #[impAlign, accImp]

/-- Emit the public `unit_realizes` theorem, returning `none` if any function cannot be realized. -/
def emitUnitRealizes (ctx : UnitBridgeCtx) : TermElabM (Option Name) := do
  let unitRealizesName := ctx.prefixName ++ `unit_realizes
  let impSpecProps (c specs : Expr) : TermElabM (List Expr) :=
    ctx.imports.mapM fun (impSym, impSig, _) => do
      let sp := mkApp2 (tc ``Core.Spec.mk) (toExpr impSig) (mkApp c (mkStrLit impSym))
      mkEq (mkApp specs (mkStrLit impSym)) (← mkAppM ``Option.some #[sp])
  let impContractProps (c : Expr) : TermElabM (List Expr) :=
    ctx.imports.mapM fun (impSym, _, impDecl) =>
      mkEq (mkApp c (mkStrLit impSym))
        (mkApp (tc ``Core.Spec.contract) (tc (impDecl.name ++ `coreSpec)))
  let unitRealizesTy ←
    withLocalDeclD `__mp_w unitWidthTy fun w =>
        withLocalDeclD `__mp_c unitContractMapTy fun c =>
          withLocalDeclD `__mp_m unitEnvFnTy fun m =>
            withLocalDeclD `__mp_specs (tc ``Core.Specs) fun specs => do
              let hCovTy := mkApp (tc ctx.coversName) c
              let hImpSpTy := conjType (← impSpecProps c specs)
              let hImpCTy := conjType (← impContractProps c)
              let concl ← mkAppM ``Exists #[← mkUnitRealizesExPred ctx w c m specs]
              let body :=
                if ctx.imports.isEmpty then fnArrow hCovTy concl
                else fnArrow hCovTy (fnArrow hImpSpTy (fnArrow hImpCTy concl))
              mkForallFVars #[w, c, m, specs] body
  let unitRealizesVal? ←
    withLocalDeclD `__mp_w unitWidthTy fun w =>
        withLocalDeclD `__mp_c unitContractMapTy fun c =>
          withLocalDeclD `__mp_m unitEnvFnTy fun m =>
            withLocalDeclD `__mp_specs (tc ``Core.Specs) fun specs => do
              let hCovTy := mkApp (tc ctx.coversName) c
              let hImpSpTy := conjType (← impSpecProps c specs)
              let hImpCTy := conjType (← impContractProps c)
              withLocalDeclD `__mp_hcov hCovTy fun hCov =>
                  withLocalDeclD `__mp_himpSp hImpSpTy fun hImpSp =>
                    withLocalDeclD `__mp_himpC hImpCTy fun hImpC => do
                      let n := ctx.fnDataArr.size
                      let impSpecsApp := mkApp2 (tc ``unitImportSpecs) c ctx.importsExpr
                      let mut specsChain := Array.mkEmpty (n + 1)
                      specsChain := specsChain.push impSpecsApp
                      for i in [0:n] do
                        specsChain :=
                          specsChain.push
                            (mkApp3 (tc ``unitExtendSpecs) c specsChain[i]!
                              ctx.fnDataArr[i]!.singleton)
                      let hCoversProjs ← conjProjs hCov ctx.fns.length
                      let hImpCProjs ← conjProjs hImpC ctx.imports.length
                      let hImpSpProjs ← conjProjs hImpSp ctx.imports.length
                      let some fnsReal ←
                        proveFnsRealize w c impSpecsApp ctx.importsExpr ctx.fnDataArr ctx.tailLists
                            specsChain ctx.fnIndex ctx.impIndex 0 ctx.imports hCoversProjs
                            hImpCProjs | return none
                      let impResolve ← proveImportsResolve ctx c specs hImpSpProjs
                      let importsListExpr := mkApp (tc ``Core.Module.imports) ctx.mMod
                      let fnsGoalTy :=
                        mkApp4 (tc ``UnitFnsRealize) w c
                          (mkApp2 (tc ``unitImportSpecs) c importsListExpr)
                          (mkApp (tc ``Core.Module.fns) ctx.mMod)
                      let fnsRealAligned ←
                        mkAppM ``Eq.mp #[← kernelEqRefl (← inferType fnsReal) fnsGoalTy, fnsReal]
                      let eqM ←
                        kernelEqRefl (mkApp2 (tc ctx.extMeaningName) w m)
                            (←
                              withLocalDeclD `__mp_o (tc ``Millipede.Oracle) fun o =>
                                  mkLambdaFVars #[o]
                                    (mkApp4 (tc ``Link.moduleEnv) w o (mkApp m o) ctx.mMod))
                      let eqS ←
                        kernelEqRefl (mkApp2 (tc ctx.extSpecsName) c specs)
                            (mkApp3 (tc ``unitExtendSpecs) c specs
                              (mkApp (tc ``Core.Module.fns) ctx.mMod))
                      let bodyConj ← conjIntro [eqM, eqS, impResolve, fnsRealAligned]
                      let exVal ←
                        mkAppOptM ``Exists.intro
                            #[some (tc ``Core.Module),
                              some (← mkUnitRealizesExPred ctx w c m specs), some ctx.mMod,
                              some bodyConj]
                      if ctx.imports.isEmpty then
                        pure (some (← mkLambdaFVars #[w, c, m, specs, hCov] exVal))
                      else
                        pure (some (← mkLambdaFVars #[w, c, m, specs, hCov, hImpSp, hImpC] exVal))
  let some unitRealizesVal := unitRealizesVal? | return none
  addPublicTheorem unitRealizesName unitRealizesTy unitRealizesVal
  return some unitRealizesName

/-- Emit the unit-level `Sources` bridge declarations under `prefixName` for `coreModule` and
`fns` (whose symbols are already proved and concrete). Returns `none` if any function or import
cannot be realized cleanly. -/
def publishUnitBridge (prefixName : Name) (ifaceExportsExpr : Expr) (coreModule : Core.Module)
    (fns : List LocalFn) (privPrefix : String) : TermElabM (Option UnitBridge) := do
  let some ctx ←
    prepareUnitBridgeCtx? prefixName ifaceExportsExpr coreModule fns privPrefix | return none
  emitUnitBridgeDefs ctx coreModule
  let contractsPresName ← emitContractsPreserves ctx
  let coversOfName ← emitCoversOf ctx
  let coversSelfName ← emitCoversSelf ctx
  let extSpecsSelfName ← emitExtendSpecsSelf ctx
  let extSpecsPresName ← emitExtendSpecsPreserves ctx
  let some unitRealizesName ← emitUnitRealizes ctx | return none
  return some
      { extendMeaning := ctx.extMeaningName
        extendSpecs := ctx.extSpecsName
        contracts := ctx.contractsName
        covers := ctx.coversName
        contractsPreserves := contractsPresName
        coversOf := coversOfName
        coversSelf := coversSelfName
        extendSpecsSelf := extSpecsSelfName
        extendSpecsPreserves := extSpecsPresName
        unitRealizes := unitRealizesName
        imports := coreModule.imports }

/-- Attempt to emit the unit-level `Sources` bridge for `coreModule` at `mp unit`, leaving
the environment unchanged if any function or import cannot be realized cleanly. -/
def tryBuildUnitBridge (coreModule : Core.Module) : TermElabM (List (String × Core.Sig)) := do
  let saved ← getEnv
  try
    let modName := saved.mainModule
    let fns := moduleFns saved
    let privPrefix := s!"_private.{modName}.0."
    let ifaceExports ←
      mkAppM ``List.map
          #[tc ``Core.Decl.name, mkApp (tc ``Core.Interface.exports) (tc (modName ++ `interface))]
    match ← publishUnitBridge modName ifaceExports coreModule fns privPrefix with
    | some bridge =>
      return bridge.imports
    | none =>
      setEnv saved;
      return []
  catch _ =>
    setEnv saved
    return []

@[command_elab mpUnit]
def elabMpUnit : CommandElab := fun stx => do
  requireModule stx "mp unit"
  let env ← getEnv
  if (findUnit? env env.mainModule).isSome then
    throwErrorAt stx "this module's unit is already published"
  refuseTaken [env.mainModule ++ `interface] m!"the names of the module's interface"
  let units ← compileCurrentUnits stx
  let some (_, first) := units.head?
    | throwErrorAt stx "`mp.targets` lists no target"
  if mp.optReport.get (← getOptions) then
    if let some toolchain := (← requestedTargets stx).head?.bind toolchainNamed? then
      logOptReport stx toolchain
  -- the interface's constant first, so that the unit is published only once it is made
  let coreModule ← liftCoreM currentModule
  liftTermElabM do
      addMpDef (env.mainModule ++ `interface) (mkConst ``Core.Interface)
          (toExpr (publicInterface first.interface (privateSymbols env))) (expose := true)
  let sourceImports ← liftTermElabM (tryBuildUnitBridge coreModule)
  for (target, unit) in units do
    modifyEnv fun env =>
        unitExt.addEntry env
          { moduleName := env.mainModule, target := target, interface := unit.interface,
            unproved := unprovedFns env, object := some unit.object, generics := unit.generics,
            genericCalls := unit.genericCalls, instances := unit.instances,
            cImports := unit.cImports, imports := unit.imports, privateSyms := privateSymbols env,
            sourceImports }

@[command_elab mpEmit] def elabMpEmit : CommandElab := fun stx => do
  let `(mp emit $[$module?:ident]? $pathLit:str) := stx | throwUnsupportedSyntax
  let path := pathLit.getString
  match module? with
  | none =>
    let some toolchain := (← requestedTargets stx).head?.bind toolchainNamed?
      | throwErrorAt stx "`mp.targets` lists no target"
    Emit.writeObjectFile path
      (localizeSymbols (← currentUnit stx toolchain).object (privateSymbols (← getEnv)))
  | some moduleId =>
    match findUnit? (← getEnv) moduleId.getId with
    | some { object := some object, privateSyms, .. } =>
      Emit.writeObjectFile path (localizeSymbols object privateSyms)
    | some _ => throwErrorAt moduleId "the object of `{moduleId.getId}` is not visible; it is \
        read by a file that only links, which is not a module"
    | none => throwErrorAt moduleId "`{moduleId.getId}` publishes no unit"

end Millipede.Meta
