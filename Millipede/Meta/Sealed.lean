module

public import Millipede.Meta.Statements
public meta import Millipede.Meta.Statements

/-!
# The check that a proof sees other functions only through their contracts

Within its own module, a function is seen through its declaration alone once `mp def` has made
its proofs. `checkSealed` checks each proof again in the kernel with the bodies of the module's
other functions sealed as opaque constants, together with the lemmas of the module it uses, so a
proof that unfolds another function's body by any route is refused.

A proof may use a statement about another function, of this module or imported, only when it is
one of that function's contract theorems as `mp def` or `mp prove` made them, which an extension
records and publishes, or when it holds by definition with the bodies sealed, as an equation
lemma of `g.Agrees` does. Any other theorem about another function may have been proved from its
body, by its own module or by a module that imports it with `import all`, so it is refused
whatever its name. A theorem under the name of a contract theorem that `mp` did not make is not
recorded, and `mp` does not count it as proved. `keepNewConstantsPrivate` keeps the lemmas a
tactic realizes on demand private to the module, so the public part does not depend on which
lemmas the proofs needed.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-- The constants that `e` uses and `before` lacks, looked up in `after`, each listed after the
new constants it uses, or `none` when one of them is not a definition or a theorem. -/
partial def newConstants (before after : Environment) (e : Expr)
    (acc : NameSet × Array ConstantInfo := ({}, #[])) : Option (NameSet × Array ConstantInfo) :=
  e.getUsedConstants.foldlM (init := acc) fun (seen, order) c => do
    if seen.contains c || before.contains c then
      return (seen, order)
    let info ← after.find? c
    let value ←
      match info with
      | .defnInfo d =>
        some d.value
      | .thmInfo t =>
        some t.value
      | _ =>
        none
    let acc ← newConstants before after info.type (seen.insert c, order)
    let (seen, order) ← newConstants before after value acc
    return (seen, order.push info)

/-- Replace `value`'s uses of the constants that a tactic added since `before` by private copies,
and set the environment back to `before` with only those copies added. Lean adds the lemmas a
tactic realizes on demand under reserved names, such as the equations and splitter of a `match`
or the equations of a library function, and exports each into the public part of the module
whatever its name, so the public part would depend on which lemmas the proofs of the bodies
needed. A copy is named after its original with the suffix `_mp`, and is shared by later proofs
when they need the same lemma. When a new constant is neither a definition nor a theorem, the
environment stays as the tactic left it. -/
def keepNewConstantsPrivate (before : Environment) (value : Expr) : MetaM (Expr × NameSet) := do
  let some (_, order) :=
    newConstants (before.setExporting false) ((← getEnv).setExporting false) value
    | return (value, {})
  setEnv before
  let rename (copies : NameMap Name) (e : Expr) : Expr :=
    e.replace fun
      | .const n us => (copies.find? n).map (mkConst · us)
      | _ => none
  let mut copies : NameMap Name := {}
  let mut auxThms : NameSet := {}
  for info in order do
    let base := mkPrivateName before (privateToUserName info.name ++ `_mp)
    let type := ShareCommon.shareCommon (rename copies info.type)
    let value := ShareCommon.shareCommon (rename copies (info.value? (allowOpaque := true)).get!)
    -- a copy made for an earlier proof is shared when it is the same, and otherwise numbered
    let mut k := 1
    repeat
      let copy := if k == 1 then base else base.appendIndexAfter k
      match (← getEnv).setExporting false |>.find? copy with
      | some old =>
        if old.type == type && old.value? (allowOpaque := true) == some value then
          copies := copies.insert info.name copy
          if info matches .thmInfo _ then
            auxThms := auxThms.insert copy
          break
        k := k + 1
      | none =>
        addDecl <|
            match info with
            | .defnInfo d =>
              .defnDecl
                { d with
                  name := copy, type, value }
            | _ => .thmDecl { name := copy, levelParams := info.levelParams, type, value }
        copies := copies.insert info.name copy
        if info matches .thmInfo _ then
          auxThms := auxThms.insert copy
        break
  return (rename copies value, auxThms)

/-- Whether the constant `c` is a contract theorem as `mp def` or `mp prove` made it: recorded as
one, and stating what `mp` states of its function. -/
def isMpContract (c : Name) : TermElabM Bool := do
  let env := (← getEnv).setExporting false
  let some fn := contractFn? env c | return false
  let (some decl, some info) := (findFn? env fn, env.find? c) | return false
  let some stmt ←
    (try
        contractStatement decl c
      catch _ =>
        pure none) | return false
  isDefEq info.type stmt

/-- The constants that stand for a function other than `owner` or for a statement about its body,
each with its function: its normal form, the definitions that hold the bodies of a function of
this module, and its `Agrees`, `DenoteEq`, `SafeGoal`, `Contract` and `CostLe`. -/
def fnConstants (env : Environment) (owner : Name) : NameMap Name :=
  Id.run do
    let mut fns : NameMap Name := {}
    for (name, _) in (declExt.getState env).toList do
      if name != owner then
        for part in [Name.anonymous, `Agrees, `DenoteEq, `SafeGoal, `Contract, `CostLe] do
          fns := fns.insert (name ++ part) name
    for fn in moduleFns env do
      if fn.name != owner then
        for c in bodyConsts env fn.toFnDecl do
          fns := fns.insert c fn.name
    return fns

/-- The constants that `e` uses, with the structure of each projection, which `foldConsts`
visits as it visits a constant. -/
def usedConstants (e : Expr) : Array Name :=
  e.getUsedConstants

/-- What `mentionedFn` knows: the function each constant looked through mentions, if any, and the
constants it is still looking through, each with its depth. -/
structure Mentions where
  /-- the function each constant looked through mentions, if any -/
  known : NameMap (Option Name) := {}
  /-- the constants being looked through, by depth -/
  open_ : NameMap Nat := {}

/-- The function among `fns` that `e` mentions, looking through the types and the visible values
of the definitions it uses and through the constructors of the inductive types and structures it
uses, whose fields may state a fact about a function, with the least depth of a constant still
being looked through that `e` reaches, or `depth` when it reaches none. A constant reached again
while it is looked through, as an inductive type is from its constructors, mentions what its
first visit finds; a constant whose search reached one opened before it is not recorded as
mentioning nothing, since that search is not finished, so what is known of a constant does not
depend on the order the constants are looked through. -/
partial def mentionedFn (env : Environment) (fns : NameMap Name) (e : Expr) (depth : Nat := 0) :
    StateM Mentions (Option Name × Nat) := do
  let mut low := depth
  for c in usedConstants e do
    if let some fn := fns.find? c then
      return (some fn, low)
    if isLeanConst env c then
      continue
    if let some known := (← get).known.find? c then
      if known.isSome then
        return (known, low)
      continue
    if let some d := (← get).open_.find? c then
      low := min low d
      continue
    modify fun m => { m with open_ := m.open_.insert c depth }
    let look (e : Expr) := mentionedFn env fns e (depth + 1)
    let (found, reached) ←
      match env.find? c with
      | some (.defnInfo d) =>
        do
          let (t, l) ← look d.type
          if t.isSome then
            pure (t, l)
          else
            let (v, l') ← look d.value
            pure (v, min l l')
      | some (.inductInfo i) =>
        do
          let (t, l) ← look i.type
          if t.isSome then
            pure (t, l)
          else
            i.ctors.foldlM (init := (none, l)) fun (acc, l) k => do
                if acc.isSome then
                  return (acc, l)
                let (r, l') ← look (mkConst k)
                return (r, min l l')
      | some (.ctorInfo k) =>
        look k.type
      | _ =>
        pure (none, depth + 1)
    modify fun m => { m with open_ := m.open_.erase c }
    if found.isSome || reached ≥ depth then
      modify fun m => { m with known := m.known.insert c found }
    else
      low := min low reached
    if found.isSome then
      return (found, low)
  return (none, low)

/-- What `checkSealed` has found of the imported constants in the file being elaborated, which
holds for every later proof of the file: an imported constant names nothing of the file, so what
it mentions does not depend on the function a proof is of. Both parts depend on the imported
Millipede functions, those that `mentionedFn` looks for, which are fixed for the file, and they
are kept with the hash of those functions' constants, `key`, and dropped when it differs. The
state belongs to the environment and is never exported, so it lasts as long as the file's
elaboration and goes back with the environment when a command fails. -/
structure SealedCache where
  /-- the hash of the imported Millipede functions' constants that both parts depend on -/
  key : UInt64 := 0
  /-- the imported constants found to mention no function -/
  mentionsNone : NameSet := {}
  /-- the imported constants a successful check passed, with the constants they use: neither
  their statements nor their visible values mention a function -/
  passed : NameSet := {}
  /-- the `(owner, moduleFns)` key for `ownerPassed` -/
  ownerKey : Name × UInt64 := (.anonymous, 0)
  /-- the file's constants that passed for `ownerKey` without using sealed bodies -/
  ownerPassed : NameSet := {}
  /-- the file's constants that passed with every `moduleFns` body sealed and no mention of any
  function -/
  universalPassed : NameSet := {}
  deriving Inhabited

initialize sealedCacheExt : EnvExtension SealedCache ←
  registerEnvExtension (pure {})

/-- Whether the statement `type` holds by definition in `sealedEnv`, where the bodies of the other
functions are opaque, as the equation lemma of a definition does: it is `∀ xs, a = b` with sides
that the kernel finds equal. Such a statement tells nothing of a body. -/
def holdsByDefinition (sealedEnv : Environment) (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ body => do
    let some (_, a, b) := body.eq? | return false
    return Kernel.isDefEqGuarded sealedEnv (← getLCtx) a b

/-- The constants of the file being elaborated that `e` uses, through the types and values of
those constants, added to `kenv` without checking, each after the constants its type and value use.
A constant of `sealedNames` is added as an opaque constant, which the kernel never unfolds, and the
types of an inductive type of the file and of its constructors are added as one declaration, from
which the kernel makes its recursors. `added` holds the constants added or found, and the result is
`none` when a constant cannot be found or added. -/
partial def addFileConstants (env : Environment) (sealedNames : NameSet) (e : Expr) :
    StateT (Kernel.Environment × NameSet) Option Unit := do
  for c in e.getUsedConstants do
    if (← get).2.contains c || (env.getModuleIdxFor? c).isSome then
      continue
    -- an auxiliary that realizing a lemma made, such as a splitter's `_sparseCasesOn_2`, is in
    -- the kernel's environment but not always found here
    let some info := env.find? c | failure
    modify fun (k, added) => (k, added.insert c)
    let sealed := sealedNames.contains c
    unless info matches .inductInfo _ | .ctorInfo _ | .recInfo _ do
      addFileConstants env sealedNames info.type
      unless sealed do
        (info.value? (allowOpaque := true)).forM (addFileConstants env sealedNames)
    let decl ←
      match info with
      | .defnInfo d =>
        pure <|
            if sealed then
              .opaqueDecl
                { d with
                  isUnsafe := false, all := [c] }
            else .defnDecl d
      | .thmInfo t =>
        pure (.thmDecl t)
      | .opaqueInfo o =>
        pure (.opaqueDecl o)
      | .axiomInfo a =>
        pure (.axiomDecl a)
      | .ctorInfo k =>
        addFileConstants env sealedNames (mkConst k.induct);
        return
      | .recInfo r =>
        addFileConstants env sealedNames (mkConst r.getMajorInduct);
        return
      | .inductInfo i =>
        do
          let types ←
            i.all.mapM fun n => do
                let .inductInfo t ← env.find? n | failure
                let ctors ← t.ctors.mapM fun k => return { name := k, type := (← env.find? k).type }
                pure { name := n, type := t.type, ctors : InductiveType }
          modify fun (k, added) =>
              (k,
                types.foldl (init := added) fun s t =>
                  t.ctors.foldl (·.insert ·.name) (s.insert t.name))
          for t in types do
            addFileConstants env sealedNames t.type
            for k in t.ctors do
              addFileConstants env sealedNames k.type
          pure (.inductDecl i.levelParams i.numParams types i.isUnsafe)
      | .quotInfo _ =>
        return
    let (k, added) ← get
    set (← (Kernel.Environment.addDeclWithoutChecking k decl).toOption, added)

/-- The kernel environment in which `checkSealed` first checks a proof of `type` by `value`: the
imported constants, and the file's constants that the proof uses through the types and values of
the constants it uses, with the bodies `sealedNames` of the module's other functions as opaque
constants. It starts from the environment just after the imports, so it does not wait for the
kernel's checks of the file's declarations, which run in the background, and it adds the file's
constants unchecked, as those checks will. It is `none` when the imports are not known or a
constant cannot be found or added. -/
def sealedKernelEnv? (env : Environment) (sealedNames : List Name) (type value : Expr) :
    Option Kernel.Environment := do
  let names := sealedNames.foldl (·.insert ·) {}
  let ((), kenv, _) ←
    (do
            addFileConstants env names type;
            addFileConstants env names value).run
        ((← env.importEnv?).toKernelEnv, {})
  return kenv

/-- The file's kernel environment with every constant checked and the bodies `sealedNames` as
opaque constants, which waits for the kernel's checks. It holds every constant of
`sealedKernelEnv?`, the same, so what checks there checks here too. -/
def sealedCheckedEnv (env : Environment) (sealedNames : List Name) : Kernel.Environment :=
  sealedNames.foldl (init := env.toKernelEnv) fun kenv n =>
    match env.find? n with
    | some (.defnInfo d) =>
      (kenv.addDeclWithoutChecking
            (.opaqueDecl
              { d with
                isUnsafe := false, all := [n] })).toOption.getD
        kenv
    | _ => kenv

/-- Check a proof of a theorem of the function `owner`, with the bodies of the current module's
other functions sealed: each constant that holds one becomes an opaque constant, which the kernel
never unfolds. The proof is checked again in the kernel, and so is each constant of the module
that it uses, through the constants that they use in turn.

Every constant used, of this module or imported, whose statement mentions another Millipede
function, directly, through a definition, or through the fields of an inductive type or structure
that it uses or projects from, is refused unless it is one of that function's contract theorems
as `mp def` or `mp prove` made them, or a statement that holds by definition with the bodies
sealed. A theorem proved any other way may rest on the function's body, which its own module
and a module that imports it with `import all` see. Return why the proof is refused, if it is. -/
def checkSealed (owner : Name) (type value : Expr) (auxThms : NameSet := {})
    (tactic : Bool := true) : TermElabM (Option MessageData) := do
  let env := (← getEnv).setExporting false
  let others := (moduleFns env).filter (·.name != owner) |>.map (·.toFnDecl)
  let sealedNames := others.flatMap (bodyConsts env)
  -- a proof names another function's normal form, as its contract does, but nothing else of it
  let hidden := others.flatMap fun fn => (bodyConsts env fn).filter (· != fn.name)
  let fns := fnConstants env owner
  -- a check that fails in the environment built without waiting is done again in the checked
  -- one, so a refusal never comes from a constant that the first lacks
  let fast :=
    Thunk.mk fun _ => (sealedKernelEnv? env sealedNames type value).map Environment.ofKernelEnv
  let sealedEnv := Thunk.mk fun _ => Environment.ofKernelEnv (sealedCheckedEnv env sealedNames)
  let checksIn (sealedEnv : Environment) (type value : Expr) : Bool :=
    match Kernel.check sealedEnv {} value with
    | .ok ty => Kernel.isDefEqGuarded sealedEnv {} ty type
    | .error _ => false
  let checks (type value : Expr) : Bool :=
    fast.get.any (checksIn · type value) || checksIn sealedEnv.get type value
  let refusal := "which a proof sees only through its declaration and contract"
  if tactic then
    unless checks type value do
      return some m!"the proof unfolds the body of another function of this module, {refusal}"
  -- what earlier proofs of the file found of imported constants, which are neither of the file
  -- nor private; an exemption of an `Agrees` or a `coreSpec` is never kept
  let cacheable (c : Name) := (env.getModuleIdxFor? c).isSome && !isPrivateName c
  let key := hash (fns.toList.filter fun (c, _) => cacheable c)
  let cache := sealedCacheExt.getState env
  let cache := if cache.key == key then cache else { key }
  let ownerKey := (owner, hash ((moduleFns env).map (·.name)))
  let ownerPassed := if cache.ownerKey == ownerKey then cache.ownerPassed else {}
  let ownerSet : NameSet :=
    Id.run do
      let mut s : NameSet := {}
      for part in [Name.anonymous, `Agrees, `DenoteEq, `SafeGoal, `Contract, `CostLe] do
        s := s.insert (owner ++ part)
      if let some d := findFn? env owner then
        for c in bodyConsts env d do
          s := s.insert c
      return s
  let mut known : Mentions :=
    { known := cache.mentionsNone.foldl (init := {}) fun m c => m.insert c none }
  let mut passed : Array Name := #[]
  let mut localPassed : Array Name := #[]
  let mut usesSealed := false
  let mut usesOwner := false
  -- the constants to look at, in the order they are found, from `next` on
  let mut todo := usedConstants type ++ usedConstants value
  let mut next := 0
  let mut seen : NameSet := {}
  while h : next < todo.size do
    let c := todo[next]
    next := next + 1
    if ownerSet.contains c then
      usesOwner := true
    if
        seen.contains c || isLeanConst env c || cache.passed.contains c ||
          cache.universalPassed.contains c ||
          ownerPassed.contains c then
      continue
    seen := seen.insert c
    if hidden.contains c then
      return some
          m!"the proof names `{privateToUserName c}`, the body of another function of \
        this module, {refusal}"
    if ← isMpContract c then
      continue
    let some info := env.find? c | continue
    -- auxiliary theorems created by a tactic during the current proof are checked in `sealedEnv`
    -- below, and every constant they use is checked here, so their statements need not be checked
    if !auxThms.contains c then
      -- an inductive type or structure states what its constructors' fields state
      let stmt := if info matches .inductInfo _ then Lean.mkConst c else info.type
      let ((fn?, _), known') := (mentionedFn env fns stmt).run known
      known := known'
      if let some fn := fn? then
        unless ← holdsByDefinition sealedEnv.get info.type do
          return some
              m!"the proof uses `{privateToUserName c}`, a statement about `{fn}` that is \
            not one of its contract theorems as `mp def` and `mp prove` made them, {refusal}"
    if sealedNames.contains c then
      usesSealed := true
      continue
    if (env.getModuleIdxFor? c).isSome then
      -- `g.Agrees`, which `mp def g` makes in `g`'s own module, says what it means for a meaning
      -- to agree with `g`; its value names `g` but nothing of its body, and every caller's
      -- `denote_eq` takes it, from an import as from its own module (DECISIONS 17); likewise
      -- `g.coreSpec`, `g`'s contract over Core values, whose postcondition names `g` to say that
      -- a call gives the normal form's result, and which every caller's `safe` reads
      let partOf? : Option Name :=
        if c.isStr && ["Agrees", "coreSpec"].contains c.getString! then some c.getPrefix else none
      if let some fn := partOf? then
        -- only the `Agrees` or `coreSpec` that `mp def` made and recorded in `fn`'s own module,
        -- with the type it gives it; the record's import already requires `fn`'s module to have
        -- made it
        let recorded :=
          contractFn? env c == some fn && (findFn? env fn).isSome &&
            env.getModuleIdxFor? c == env.getModuleIdxFor? (fn ++ `sig)
        -- after the parameters of a generic function, as `withGenericVars` binds them
        let generic := ((findFn? env fn).map (genericBinderNames ·)).getD #[]
        let peeled :=
          (List.range generic.size).foldl (init := info.type) fun e _ =>
            match e with
            | .forallE _ _ body _ => body
            | e => e
        let shaped :=
          match c.getString!, peeled with
          | "Agrees", .forallE _ (.const ``Millipede.Core.FnMeaning []) (.sort .zero) _ => true
          | "coreSpec", .const ``Millipede.Core.Spec [] => true
          | _, _ => false
        if recorded && shaped then
          continue
      -- any other imported definition is judged by its visible value too, which may carry a claim
      -- about a function and its proof even when its type names none
      if let some v := info.value? (allowOpaque := true) then
        let ((fn?, _), known') := (mentionedFn env fns v).run known
        known := known'
        if let some fn := fn? then
          return some
              m!"the proof uses `{privateToUserName c}`, whose value is a statement about \
            `{fn}` that is not one of its contract theorems as `mp def` and `mp prove` made them, \
            {refusal}"
        todo := todo ++ usedConstants v
      if cacheable c then
        passed := passed.push c
      continue
    let some v := info.value? (allowOpaque := true) | continue
    let levels := info.levelParams.map fun _ => Level.zero
    let t := info.type.instantiateLevelParams info.levelParams levels
    let v := v.instantiateLevelParams info.levelParams levels
    unless checks t v do
      return some
          m!"the proof uses `{privateToUserName c}`, which unfolds the body of another \
        function of this module, {refusal}"
    if !auxThms.contains c then
      localPassed := localPassed.push c
    todo := todo ++ usedConstants t ++ usedConstants v
  if !tactic && (usesSealed || !auxThms.isEmpty) then
    unless checks type value do
      return some m!"the proof unfolds the body of another function of this module, {refusal}"
  -- every constant the check went through passed, so the imported ones pass for later proofs
  let mentionsNone :=
    known.known.foldl (init := cache.mentionsNone) fun s c fn? =>
      if fn?.isNone && cacheable c then s.insert c else s
  let ownerPassed' := if usesSealed then ownerPassed else localPassed.foldl (·.insert ·) ownerPassed
  let universalPassed' :=
    if !usesSealed && !usesOwner && auxThms.isEmpty then
      localPassed.foldl (·.insert ·) cache.universalPassed
    else cache.universalPassed
  modifyEnv
      (sealedCacheExt.setState ·
        { cache with
          mentionsNone
          passed := passed.foldl (·.insert ·) cache.passed
          ownerKey
          ownerPassed := ownerPassed'
          universalPassed := universalPassed' })
  return none

end Millipede.Meta
