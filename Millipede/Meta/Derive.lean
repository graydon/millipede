module

public import Millipede.Meta.Command
public meta import Millipede.Meta.Command

/-!
# `deriving Data` and `deriving Linear`

`deriving Data` makes a Lean structure or enum usable in Millipede. It gives the type an instance
of `Data`, whose Core type lists the structure's fields in declaration order, or the enum's
constructors with their payloads, and whose encoding gives a structure's fields or an enum's tag
and payload. The payload of a constructor of several fields is the structure of those fields. It
also proves `T.layout_ty`, which says that the instance's Core type is the type that `mp def`
gives values of `T` in Core terms, so the compiler lays them out by the type the encoding is made
for. A type with type or size parameters, which its fields' types name, gets one instance for
every value of them given `Data` of each type, whose Core type is that of its fields at those
values, and a type with indices one instance for every value of them, which its Core type does
not depend on. A field whose type is a proposition is ghost data, which the instance leaves out,
and a structure with ghost data also gets its checked constructor `T.mk?`, as
`Millipede/Meta/Ghost.lean` describes.

`deriving Linear, Data` declares the type linear: `Linear` comes first, so the `Data` instance
made after it sets the `linear` flag of the Core type.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- What an instance for the type `decl` is stated over: the type's parameters as implicit
binders, and the type applied to them. -/
structure InstanceHead where
  /-- the parameters, as implicit binders -/
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- the type applied to its parameters -/
  self : Term

/-- The parameters of the type `decl` as binders, each type parameter followed by its `Data`
instance, and the type applied to them, for `k` to read with the parameters in scope. -/
def withInstanceHead {α : Type} (decl : Name) (k : InstanceHead → Array Expr → TermElabM α) :
    TermElabM α :=
  withTypeParams decl fun params self => do
    let types := ((← layoutParamsOf decl params).filter (·.2 matches .type _)).map (·.1)
    let binders ←
      params.toList.zipIdx.toArray.flatMapM fun (p, k) => do
          let x := mkIdent (← p.fvarId!.getUserName)
          let binder ← `(bracketedBinder| {$x : $(← PrettyPrinter.delab (← inferType p))})
          if types.contains k then
            return #[binder, ← `(bracketedBinder| [Millipede.Data $x])]
          return #[binder]
    k { binders, self := ← PrettyPrinter.delab self } params

/-- Generate an opaque (`@[expose]`, not `@[reducible]`) field setter `T.set_<f>` and its
`@[grind =]` projection rules for each data field `f` of `decl` that no ghost field mentions,
when the structure has at least 20 data fields. Small structures keep inline constructor updates
so manual `simp only` proofs continue to reduce projections directly. -/
def structSetters (decl : Name) : CommandElabM Unit := do
  let (paramBinders, self, fields, mentioned) ← liftTermElabM <| withTypeParams decl fun params self => do
    let fields ← (← structFieldTypesAt decl params).toArray.mapM fun (f, t) =>
      return (f, ← PrettyPrinter.delab t)
    if fields.size < 20 then
      return (#[], ← PrettyPrinter.delab self, #[], {})
    let paramBinders ← params.mapM fun p => do
      let x := mkIdent (← p.fvarId!.getUserName)
      `(bracketedBinder| {$x : $(← PrettyPrinter.delab (← inferType p))})
    let kinds := (← fieldKinds? decl).getD []
    let mentioned : NameSet := kinds.foldl (init := {}) fun acc k =>
      if k.ghost then k.mentions.foldl (·.insert ·) acc else acc
    return (paramBinders, ← PrettyPrinter.delab self, fields, mentioned)
  if fields.isEmpty then
    return
  let s := mkIdent `__mp_s
  let v := mkIdent `__mp_v
  for (f, fTy) in fields do
    if mentioned.contains f then
      continue
    let setterName := structSetterName decl f
    let setterId := rootIdent setterName
    elabCommand (← `(@[expose] public def $setterId $paramBinders* ($s : $self) ($v : $fTy) : $self :=
      { $s with $(mkIdent f):ident := $v }))
    let setterApp ← `(($setterId $s $v))
    for (g, _) in fields do
      let thmId := rootIdent (setterName ++ g)
      let rhs : Term ← if f == g then pure (v : Term) else `(($s).$(mkIdent g):ident)
      elabCommand (← `(@[grind =] public theorem $thmId $paramBinders* ($s : $self) ($v : $fTy) :
        ($setterApp).$(mkIdent g):ident = $rhs := rfl))

/-- The `Data` instance of a structure: its fields in order. -/
def structDataInstance (decl : Name) : CommandElabM Unit := do
  let x := mkIdent `x
  let (head, tys, vals, linear) ← liftTermElabM <| withInstanceHead decl fun head params => do
    let fields ← structFieldTypesAt decl params
    let tys ← fields.mapM fun (_, t) => do `(Millipede.Data.ty $(← PrettyPrinter.delab t))
    let vals ← fields.mapM fun (f, _) => `(Millipede.Data.toVal ($x).$(mkIdent f):ident)
    return (head, tys.toArray, vals.toArray, quote (← linearDecl decl))
  let (binders, self) := (head.binders, head.self)
  elabCommand (← `(public instance $(rootIdent (decl ++ `instData)):ident $binders* : Millipede.Data $self where
    ty := Millipede.Core.Ty.struct (Millipede.Core.TyList.ofList [$tys,*]) $linear
    toVal $x:ident := Millipede.Core.Val.agg [$vals,*]))
  -- the encoding as a rewrite rule, which the proofs of `f.denote_eq` use
  elabCommand (← `(@[simp] public theorem $(rootIdent (decl ++ `toVal_eq)) $binders*
      ($x : $self) : Millipede.Data.toVal $x = Millipede.Core.Val.agg [$vals,*] := (rfl)))
  structSetters decl

/-- The `Data` instance of an enum: its constructors' payloads in order, `Unit` for a constructor
without a field and the structure of the fields for one with several, and each value as its
constructor's tag with its payload. -/
def enumDataInstance (decl : Name) : CommandElabM Unit := do
  let (head, ctors, linear) ← liftTermElabM <| withInstanceHead decl fun head params => do
    let ctors ← (← ctorFieldTypesAt decl params).mapM fun (ctor, fields) => do
      let tys ← fields.mapM fun (_, t) => PrettyPrinter.delab t
      let xs := (List.range fields.length).toArray.map fun k => mkIdent (.mkSimple s!"p{k}")
      return (ctor, tys.toArray, xs)
    return (head, ctors, quote (← linearDecl decl))
  let (binders, self) := (head.binders, head.self)
  let mut tys : Array Term := #[]
  let mut pats : Array Term := #[]
  let mut vals : Array Term := #[]
  for ((ctor, fieldTys, xs), tag) in ctors.zipIdx do
    let payloads ← xs.mapM fun x => `(Millipede.Data.toVal $x)
    let fieldDatas ← fieldTys.mapM fun t => `(Millipede.Data.ty $t)
    let (ty, payload) ← match fieldTys.size with
      | 0 => pure (← `(Millipede.Core.Ty.unit), ← `(Millipede.Core.Val.unit))
      | 1 => pure (fieldDatas[0]!, payloads[0]!)
      | _ => pure (← `(Millipede.Core.Ty.struct (Millipede.Core.TyList.ofList [$fieldDatas,*]) false),
          ← `(Millipede.Core.Val.agg [$payloads,*]))
    tys := tys.push ty
    pats := pats.push (← if xs.isEmpty then `(($(mkCIdent ctor) : $self))
      else `(($(mkCIdent ctor) $xs* : $self)))
    vals := vals.push (← `(Millipede.Core.Val.enum $(quote tag) $payload))
  elabCommand (← `(public instance $(rootIdent (decl ++ `instData)):ident $binders* : Millipede.Data $self where
    ty := Millipede.Core.Ty.enum (Millipede.Core.TyList.ofList [$tys,*]) $linear
    toVal $[| $pats => $vals]*))
  -- the encoding of each constructor as a rewrite rule, which the proofs of `f.denote_eq` use
  for (((_, fieldTys, xs), pat, val), tag) in (ctors.zip (pats.zip vals).toList).zipIdx do
    let thm := rootIdent (decl ++ Name.appendIndexAfter `toVal_eq tag)
    let fieldBinders ← (xs.zip fieldTys).mapM fun (x, t) => `(bracketedBinder| ($x : $t))
    elabCommand (← `(@[simp] public theorem $thm $binders* $fieldBinders* :
        Millipede.Data.toVal $pat = $val := (rfl)))
  -- precompute each constructor's `Typed.Ctor` evidence so `match` translation avoids re-proving it
  let cExpr ← `(Millipede.Typed.Code.mk $self inferInstance)
  let p := mkIdent `p
  for ((ctor, fieldTys, _xs), tag) in ctors.zipIdx do
    let env ← getEnv
    let before := (← get).messages
    let dExpr ← match fieldTys.size with
      | 0 => `(Millipede.Typed.Code.unit)
      | 1 => `(Millipede.Typed.Code.mk $(fieldTys[0]!) inferInstance)
      | _ =>
        let ds ← fieldTys.mapM fun t => `(Millipede.Typed.Code.mk $t inferInstance)
        `(Millipede.Typed.Code.fields [$ds,*])
    let dt ← `(Millipede.Typed.Code.lean $dExpr)
    let k := mkCIdent ctor
    let (pat, arm, build) ← match fieldTys.size with
      | 0 => pure (← `($k), ← `(f ()), ← `(fun (_ : $dt) => ($k : $self)))
      | 1 => pure (← `($k $p), ← `(f $p), ← `(fun ($p : $dt) => ($k $p : $self)))
      | n =>
        let ys := (List.range n).toArray.map fun i => mkIdent (.mkSimple s!"y{i}")
        let tuple ← ys.foldrM (init := ← `(())) fun y acc => `(($y, $acc))
        let parts ← (List.range n).toArray.mapM fun i => do
          let tail ← (List.range i).foldlM (init := (p : Term)) fun acc _ => `(($acc).2)
          `(($tail).1)
        pure (← `($k $ys*), ← `(f $tuple), ← `(fun ($p : $dt) => ($k $parts* : $self)))
    let others ← (ctors.zipIdx.eraseIdx tag).toArray.mapM fun ((other, otherTys, _), _) => do
      let ko := mkCIdent other
      if otherTys.isEmpty then
        `(Lean.Parser.Term.matchAltExpr| | $ko => g $ko)
      else
        let ys := (List.range otherTys.size).toArray.map fun i => mkIdent (.mkSimple s!"y{i}")
        `(Lean.Parser.Term.matchAltExpr| | $ko $ys* => g ($ko $ys*))
    let ctorDef := rootIdent (decl ++ Name.appendIndexAfter `typedCtor tag)
    elabCommand (← `(@[expose, reducible] public def $ctorDef $binders* :
        Millipede.Typed.Ctor $cExpr $dExpr where
      tag := $(quote tag)
      case := fun {A : Type} (x : $self) (f : $dt → A) (g : $self → A) =>
        match x with
        | $pat => $arm
        $others:matchAlt*
      build := $build
      build_val := fun _ => rfl
      split := fun x {A} f g => by
        cases x <;>
          first
          | exact Or.inl ⟨_, rfl, rfl⟩
          | (refine Or.inl ⟨_, ?_, rfl⟩; rfl)
          | exact Or.inr ⟨_, _, by decide, rfl, rfl⟩))
    if errorCount (← get).messages > errorCount before then
      setEnv env
      modify ({ · with messages := before })

/-- Add the instance `cls` of the structure or enum `decl`, named `decl ++ inst`, over the
instances `cls` of its type parameters, proved by `tac` after taking the value apart by its
constructor; a type for which `tac` fails gets none. -/
def derivedFact (decl inst cls : Name) (binder : Name) (tac : TSyntax `tactic) :
    CommandElabM Unit := do
  let head ← liftTermElabM <| withInstanceHead decl fun head _ => pure head
  let binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ←
    head.binders.flatMapM fun (b : TSyntax ``Lean.Parser.Term.bracketedBinder) => do
        match b with
        | `(bracketedBinder| [Millipede.Data $x]) =>
          return #[b, ← `(bracketedBinder| [$(mkCIdent cls):ident $x])]
        | _ =>
          return #[b]
  let env ← getEnv
  let before := (← get).messages
  elabCommand
      (←
        `(
public instance $(rootIdent (decl ++ inst)):ident $binders*:$(mkCIdent cls) $head.self :=
⟨fun $(mkIdent binder) => by $tac:tactic⟩))
  if errorCount (← get).messages > errorCount before then
    setEnv env
    modify ({ · with messages := before })

/-- The rewrite rules of the encoding of `decl`'s own constructors, and not of its fields' types. -/
def encodingLemmas (decl : Name) : CommandElabM (List Name) := do
  let env ← getEnv
  return ((decl ++ `toVal_eq) ::
          (List.range 256).map fun k => decl ++ Name.appendIndexAfter `toVal_eq k).filter
      env.contains

/-- The `Data.Inj` and `Data.Fits` instances of a structure or an enum, whose encoding loses
nothing and fits its Core type when its fields' encodings do. Two values with one encoding have
the same constructor, by its tag, and fields with one encoding each, and a ghost field is a proof.
A value fits field by field, each field read as a whole by `Data.admits_of_fits`. A type with a
field whose type has no such instance gets none: its values are then not read back from an
effectful call, or its admission is proved field by field at each call. -/
def factInstances (decl : Name) : CommandElabM Unit := do
  let lemmas (names : List Name) := liftTermElabM (simpArgs names.toArray)
  let enc ← encodingLemmas decl
  let injLemmas ← lemmas (enc ++ [``Millipede.Core.Val.agg.injEq, ``Millipede.Core.Val.enum.injEq,
    ``List.cons.injEq, ``and_true, ``Millipede.Data.toVal_inj])
  let (a, b, h) := (mkIdent `a, mkIdent `b, mkIdent `h)
  derivedFact decl `instDataInj ``Millipede.Data.Inj `a (← `(tactic|
    (intro $b:ident $h:ident; cases $a:ident <;> cases $b:ident <;>
      first
      | rfl
      | exact (Nat.ne_of_beq_eq_false rfl
          (congrArg (fun | Millipede.Core.Val.enum t _ => t | _ => 0) $h:ident)).elim
      | ((try simp only [$injLemmas,*] at $h:ident) <;> simp_all))))
  let fitsLemmas ← lemmas ([decl ++ `layout_ty] ++ enc ++ [``Millipede.Data.admits_struct,
    ``Millipede.Data.admitsAll_cons, ``Millipede.Data.admitsAll_nil, ``Millipede.Data.admits_enum,
    ``Millipede.Data.admitsAt_zero, ``Millipede.Data.admitsAt_succ, ``Millipede.Data.admits_unit,
    ``Bool.and_true, ``Millipede.Data.toVal_unit])
  derivedFact decl `instDataFits ``Millipede.Data.Fits `w (← `(tactic|
    (intro $a:ident; cases $a:ident <;>
      simp (disch := mp_same_ty) only [↓ Millipede.Data.admits_of_fits, $fitsLemmas,*])))

/-- The entries that the attribute `grind` has added in this file, the newest first. -/
def grindEntries (env : Environment) : List (ScopedEnvExtension.Entry Grind.Entry) :=
  (Grind.grindExt.ext.getState env).newEntries

/-- The number of declarations this file has added. -/
def localDeclCount (env : Environment) : Nat :=
  env.constants.foldStage2 (fun n _ _ => n + 1) 0

/-- Check that the `grind` tag of the ghost field `field`, which `deriving Data` has just
elaborated in the environment `after` from `before`, did no more than tag `field`: it added only
E-matching theorems of `field`, and no declaration. -/
def checkGhostTag (field : Name) (before after : Environment) : CommandElabM Unit := do
  let added := (grindEntries after).length - (grindEntries before).length
  let ok :=
    (grindEntries after).length ≥ (grindEntries before).length &&
      localDeclCount after == localDeclCount before &&
      ((grindEntries after).take added).all fun
        | .global (.ematch thm) => thm.origin == .decl field
        | _ => false
  unless ok do
    throwError "the `grind` tag of `{field}` is not the one `deriving Data` generated (a macro \
      changed it), so the command is refused"

/-- Make the checked constructor of a structure with ghost data, `decl.mk?`, and tag its ghost
fields for `grind`. A ghost field whose proposition `grind` finds no pattern in is left untagged,
and the message of the failed tag is dropped. The constructor is checked to be exactly what the
term elaborator makes of the parts `deriving Data` built, in the scope of `Classical` that its
command opens, and each tag to tag only its field. -/
def ghostDeclarations (decl : Name) : CommandElabM Unit := do
  let some ghost ← liftTermElabM (ghostDecls? decl) | return
  refuseTaken [decl ++ `mk?] m!"the names of `{decl}`'s checked constructor"
  elabGenerated ghost.checkedMk [decl ++ `mk?]
  pushScope
  try
    activateScoped `Classical
    checkGenerated (decl ++ `mk?) ghost.mkBinders ghost.mkBody ghost.mkType
  finally
    popScope
  for (field, tag) in ghost.tags do
    let messages := (← get).messages
    let before ← getEnv
    elabCommand tag
    if errorCount (← get).messages > errorCount messages then
      modify fun s => { s with messages }
    checkGhostTag field before (← getEnv)

/-- Refuse to derive the class `cls` for `decl` in a module that does not define it: a type's
layout and linearity are its own module's, which every module that names the type reads. -/
def refuseDerivedElsewhere (decl : Name) (cls : String) : CommandElabM Unit := do
  if ((← getEnv).getModuleIdxFor? decl).isSome then
    throwError "`{cls}` for `{decl}` is derived in the module that defines `{decl}`, which alone \
      gives the type its layout and its linearity"

/-- Prove `decl.layout_ty`: the Core type of the `Data` instance of `decl` is the type that
`mp def` gives its values, at every value of the type's parameters. A type with type or size
parameters has the Core type of its fields with each parameter's placeholder, as a generic body
names it, at the arguments `Data.ty T` and `n`, which the kernel checks by evaluation. -/
def layoutTheorem (decl : Name) : TermElabM Unit := do
  let saved := genericScopeExt.getState (← getEnv)
  try
    withDataParams decl fun params self => do
        let layout ← layoutParamsOf decl params
        -- the type and size parameters are the parameters of a generic body, in order
        let names ← layout.mapM fun (k, _) => params[k]!.fvarId!.getUserName
        modifyEnv (genericScopeExt.setState · names.toArray)
        let head : TyHead := { decl, type := ← abstractScope self, linear := ← linearDecl decl }
        let core := toExpr (← userTyOf head).core
        let args ←
          layout.mapM fun
              | (k, .type _) => do
                mkAppM ``Core.GenericArg.type #[← mkAppOptM ``Data.ty #[some params[k]!, none]]
              | (k, .size _) => mkAppM ``Core.GenericArg.size #[params[k]!]
        let core ←
          if layout.isEmpty then
            pure core
          else
            mkAppM ``Core.Ty.inst #[← mkListLit (mkConst ``Core.GenericArg) args, core]
        let lhs ← mkAppOptM ``Data.ty #[self, none]
        let locals :=
          (← getLCtx).getFVars.filter fun x => params.contains x || lhs.containsFVar x.fvarId!
        let thm := decl ++ `layout_ty
        let type ← mkForallFVars locals (← mkEq lhs core)
        let value ← mkLambdaFVars locals (← mkEqRefl lhs)
        addDecl <| .thmDecl { name := thm, levelParams := [], type, value }
        enableRealizationsForConst thm
  finally
    modifyEnv (genericScopeExt.setState · saved)

/-- Derive `Data` for each of `decls`, and prove that each instance's Core type is the type
`mp def` uses, at every value of the type's parameters. -/
def mkDataInstances (decls : Array Name) : CommandElabM Bool := do
  -- the instance, its rewrite rules and a checked constructor are generated as commands, which a
  -- syntax extension could change, as it could the declarations of `mp def`
  refuseForeignSyntax (← getRef) "deriving Data"
  for decl in decls do
    refuseDerivedElsewhere decl "Data"
    let env ← getEnv
    if isStructure env decl then
      structDataInstance decl
      ghostDeclarations decl
    else if let some (.inductInfo _) := env.find? decl then
      enumDataInstance decl
    else
      return false
    liftTermElabM <| layoutTheorem decl
    factInstances decl
  return true

/-- Declare each of `decls` linear, for every value of its parameters. `Data` is derived after
`Linear`, so that its instance knows the type is linear. -/
def mkLinearInstances (decls : Array Name) : CommandElabM Bool := do
  for decl in decls do
    refuseDerivedElsewhere decl "Linear"
    unless (← getEnv).find? decl matches some (.inductInfo _) do
      return false
    let (head, hasData) ←
      liftTermElabM <|
          withInstanceHead decl fun head params => do
            let self := mkAppN (mkConst decl) params
            return (head, (← synthInstance? (← mkAppM ``Data #[self])).isSome)
    if hasData then
      throwError "`Linear` is derived before `Data`, as in `deriving Linear, Data`, so that the \
        Core type of `{decl}` is linear"
    let (binders, self) := (head.binders, head.self)
    elabCommand
        (←
          `(
public instance $(rootIdent (decl ++ `instLinear)):ident $binders*:Millipede.Linear $self :=
⟨⟩))
  return true

initialize
  registerDerivingHandler ``Data mkDataInstances

initialize
  registerDerivingHandler ``Linear mkLinearInstances

end Millipede.Meta
