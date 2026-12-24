module

public import Millipede.Meta.Command
public import Millipede.Meta.Bits
public meta import Millipede.Meta.Command

/-!
# Layout declarations

Three commands describe how values are laid out in words and arrays, and each generates ordinary
`mp def` functions with contracts and the proofs of those contracts, so that a program's proofs
cite the contracts instead of reasoning about masks and shifts.

`mp bitfield T : C where f : w …` declares a structure `T` of one word or byte `bits` of type `C`,
whose fields of `w` bits each are listed from the most significant bit down and cover the whole
word. For each field `f` it makes the model `T.f : T → Nat`, the inline getter `T.getF`, which
ensures `result = x.f`, and the inline setter `T.setF`, which requires that the value fits in `w`
bits and ensures that `f` reads back the value and that every other field reads back unchanged.
The proofs cite the lemmas of `Meta/Bits.lean`, and each mask is checked by `decide` over the bits
of the word.

`mp flags S : E` declares `S`, the flag set `Flags E` of an enum `E` of at most 64 constructors
without fields, which derives `DecidableEq` and `Data`. It makes the instance `FlagEnum E`, which
gives each constructor the bit of its position, and the inline functions `S.single`, `S.insert`,
`S.erase`, `S.contains`, `S.union` and `S.inter`, whose contracts state the set they give as the
model `Flags.model : Flags E → E → Bool`. A function that takes a constructor tests it with a
`match` whose arms each use the constructor's own mask.

`mp table t : Arr T N := spec` declares the Lean constant `t` with the value `spec`, usually
`Arr.ofFn f`, and publishes `t.get : t[i] = …`, the element `i` of `spec`, so a proof cites the
specification and never the entries. It computes the entries with the kernel when the module is
elaborated and defines `t.make ()`, which builds the table from those entries as literals and
ensures `result = t`, which the kernel checks by evaluating `spec`. Core has no read-only data, so
a program builds the table once, as part of its root, and passes it by reference.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- A field of a bitfield declaration: `name : width`. -/
syntax bitfieldField := ident " : " num

/-- `mp bitfield T : C where f : w …` declares a word of type `C`, `UInt8` or `UInt64`, split into
fields from the most significant bit down. -/
syntax (name :=
  mpBitfield) (docComment)? "mp " "bitfield " ident " : " ident " where" (ppLine bitfieldField)+ :
  command

/-- One field of a bitfield, placed in its word. This is data. -/
structure BitField where
  /-- the field's name -/
  name : Name
  /-- the lowest bit of the field -/
  offset : Nat
  /-- the number of bits of the field -/
  width : Nat

/-- The fields `fields`, each a name and a width, placed from bit `size` down, refused unless they
cover the `size` bits of the word exactly and their names differ. -/
def placeFields (ref : Syntax) (size : Nat) (fields : List (Name × Nat)) :
    CommandElabM (List BitField) := do
  let total := fields.foldl (· + ·.2) 0
  unless total == size do
    throwErrorAt ref "the fields cover {total} bits, but the word has {size}; name every bit, \
      with a field for the bits that are reserved"
  if let some (f, _) := fields.find? (·.2 == 0) then
    throwErrorAt ref "the field `{f}` has no bits"
  unless (fields.map (·.1)).eraseDups.length == fields.length do
    throwErrorAt ref "two fields have the same name"
  let (_, placed) :=
    fields.foldl (init := (size, [])) fun (top, acc) (name, width) =>
      (top - width, acc ++ [{ name, offset := top - width, width }])
  return placed

/-- `getF` or `setF` for the field `f`. -/
def accessorName (verb : String) (field : Name) : Name :=
  let s := field.toString
  .mkSimple (verb ++ s.capitalize)

/-- A numeral. -/
def numLit (n : Nat) : Term :=
  Syntax.mkNumLit (toString n)

/-- Declare a bitfield: its structure, the models of its fields, and their getters and setters
with their proofs. -/
def elabBitfieldDecl (ref : Syntax) (doc? : Option (TSyntax ``Lean.Parser.Command.docComment))
    (typeId : Ident) (wordId : Ident) (fields : List (Name × Nat)) : CommandElabM Unit := do
  let byte ← match wordId.getId with
    | `UInt8 => pure true
    | `UInt64 => pure false
    | _ => throwErrorAt wordId "a bitfield is a `UInt8` or a `UInt64`"
  let size := if byte then 8 else 64
  let placed ← placeFields ref size fields
  -- names are relative to the current namespace, as the commands they are given to read them
  let typeName := typeId.getId
  let T := mkIdent typeName
  let x := mkIdent `x
  let v := mkIdent `v
  let result := mkIdent `result
  let bits := mkIdent `bits
  let doc ← doc?.getDM `(docComment| /-- A word of bit fields. This is data. -/)
  elabCommand (← `(
    $doc:docComment
    public structure $T where
      /-- the word that holds the fields -/
      $bits:ident : $wordId
      deriving Millipede.Data))
  for f in placed do
    let model := mkIdent (typeName ++ f.name)
    elabCommand (← `(
      /-- The field of the bitfield, as a number. -/
      @[expose] public def $model ($x : $T) : Nat :=
        Millipede.bitsAt $(mkIdent `x.bits.toNat) $(numLit f.offset) $(numLit f.width)))
  for f in placed do
    let model := mkIdent (typeName ++ f.name)
    let getter := mkIdent (typeName ++ accessorName "get" f.name)
    let setter := mkIdent (typeName ++ accessorName "set" f.name)
    let word : Term := if byte then mkIdent `x.bits.toUInt64 else mkIdent `x.bits
    let mask := numLit (2 ^ f.width - 1)
    let clear := numLit (2 ^ size - 1 - (2 ^ f.width - 1) * 2 ^ f.offset)
    let o := numLit f.offset
    let w := numLit f.width
    let sizeLit := numLit size
    let post := mkIdent (typeName ++ accessorName "get" f.name ++ `Post)
    -- the getter shifts the field down and masks it
    elabCommand (← `(
      set_option mp.autoProve false in
      public mp def inline $getter:ident ($x : $T) ensures $result = $(mkIdent (typeName ++ f.name)) $x :
          UInt64 :=
        $word >>> $o &&& $mask))
    elabCommand (← `(
      set_option linter.unusedSimpArgs false in
      mp prove $getter by
        intro $x:ident
        vcgen [$getter:ident]
        all_goals first
          | (simp only [$post:ident, $model:ident,
              Millipede.toNat_getField $word $o $mask $w (by decide) (by decide),
              UInt8.toNat_toUInt64, UInt64.reduceToNat]; done)
          | simp_all [Millipede.Scalar.toNat]))
    -- the setter clears the field and ors the value in, and every other field reads back
    let others := placed.filter (·.name != f.name)
    let frame ← others.mapM fun g => do
      let gm := mkIdent (typeName ++ g.name)
      `($gm $result = $gm $x)
    let readBack ← `($(mkIdent (typeName ++ f.name)) $result = $v)
    let postTerm ← (readBack :: frame).dropLast.foldrM (init := (readBack :: frame).getLast!)
      fun t acc => `($t ∧ $acc)
    -- a byte's word is narrowed back to a byte, which the field's bound shows it fits
    let set := mkIdent `set
    let value ← if byte then `(let $set:ident := $word &&& $clear ||| $v <<< $o; ⟨$(mkIdent `set.toUInt8)⟩)
      else `(⟨$word &&& $clear ||| $v <<< $o⟩)
    elabCommand (← `(
      set_option mp.autoProve false in
      public mp def inline $setter:ident ($x : $T) ($v : UInt64) requires $v < 2 ^ $w ensures $postTerm : $T :=
        $value))
    let setPost := mkIdent (typeName ++ accessorName "set" f.name ++ `Post)
    let setPre := mkIdent (typeName ++ accessorName "set" f.name ++ `Pre)
    let hv := mkIdent `hv
    let sameFact ← `(Millipede.bitsAt_setField_same (size := $sizeLit) (by decide) $hv (by decide))
    let otherFacts ← others.mapM fun _ =>
      `(Millipede.bitsAt_setField_other (size := $sizeLit) (by decide) $hv (by decide) (by decide))
    let conj ← `(⟨$(#[sameFact] ++ otherFacts.toArray),*⟩)
    let bound ← `(Millipede.setField_lt (n := $(mkIdent `x.bits.toNat)) (clear := $clear) (o := $o)
      (size := $sizeLit) (by decide) $hv (by decide))
    let lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
      (#[setPost] ++ placed.toArray.map (fun g => mkIdent (typeName ++ g.name))).mapM
        fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
    let lemmas := lemmas ++ #[← `(Lean.Parser.Tactic.simpLemma| UInt64.toNat_toUInt8),
      ← `(Lean.Parser.Tactic.simpLemma|
        Millipede.toNat_setField $word $clear $v $o $w $hv (by decide) (by decide)),
      ← `(Lean.Parser.Tactic.simpLemma| UInt8.toNat_toUInt64),
      ← `(Lean.Parser.Tactic.simpLemma| UInt64.reduceToNat)]
    elabCommand (← `(
      set_option linter.unusedSimpArgs false in
      mp prove $setter by
        intro $x:ident $v:ident
        vcgen [$setter:ident]
        all_goals have $hv : ($v).toNat < 2 ^ $w := ‹$setPre $x $v›
        all_goals try simp only [$lemmas,*] at *
        all_goals first
          | ((try rw [Nat.mod_eq_of_lt $bound]); exact $conj)
          | exact absurd $bound ‹_›
          | simp_all [Millipede.Scalar.toNat]))

/-! ## Flag sets -/

/-- `mp flags S : E` declares `S`, the flag set of the enum `E`. -/
syntax (name := mpFlags) (docComment)? "mp " "flags " ident " : " ident : command

/-- The constructors of the enum `E`, refused unless it has at most 64, none with a field, and
derives `DecidableEq`, whose `E.ofNat_ctorIdx` shows that constructors have distinct indices. -/
def flagCtors (enumId : Ident) : CommandElabM (Name × List Name) := do
  let decl ← liftCoreM (realizeGlobalConstNoOverloadWithInfo enumId)
  let some (.inductInfo ind) := (← getEnv).find? decl
    | throwErrorAt enumId "`{decl}` is not an enum"
  for ctor in ind.ctors do
    let some (.ctorInfo c) :=
      (← getEnv).find? ctor | throwErrorAt enumId "`{ctor}` is not a constructor"
    unless c.numFields == 0 && c.numParams == 0 do
      throwErrorAt enumId "the flags of a set are constructors without fields, but `{ctor}` has one"
  unless ind.ctors.length ≤ 64 do
    throwErrorAt enumId "a flag set is one word, so its enum has at most 64 constructors"
  unless (← getEnv).contains (decl ++ `ofNat_ctorIdx) do
    throwErrorAt enumId "the enum of a flag set derives `DecidableEq`, which the contracts of its \
      functions use"
  return (decl, ind.ctors)

/-- Declare a flag set: the instance that numbers the enum's constructors, the set type, and its
functions with their proofs. -/
def elabFlagsDecl (doc? : Option (TSyntax ``Lean.Parser.Command.docComment)) (setId enumId : Ident) :
    CommandElabM Unit := do
  let (decl, ctors) ← flagCtors enumId
  let E := mkIdent decl
  let S := setId
  let name (suffix : Name) := mkIdent (setId.getId ++ suffix)
  let (s, a, b, e, y, result) :=
    (mkIdent `s, mkIdent `a, mkIdent `b, mkIdent `e, mkIdent `y, mkIdent `result)
  let ofNatCtorIdx := mkIdent (decl ++ `ofNat_ctorIdx)
  elabCommand (← `(
    /-- The bit of each flag, its constructor's position. -/
    public instance : Millipede.FlagEnum $E where
      idx := $(mkIdent (decl ++ `ctorIdx))
      idx_lt flag := by cases flag <;> decide
      idx_inj x x' h := by rw [← $ofNatCtorIdx:ident x, ← $ofNatCtorIdx:ident x', h]))
  let doc ← doc?.getDM `(docComment| /-- A set of flags. -/)
  elabCommand (← `(
    $doc:docComment
    public abbrev $S := Millipede.Flags $E))
  let model (t : Term) := `(Millipede.Flags.model $t $y)
  -- a `match` over the flag, whose arm for each constructor gives `arm` of its bit
  let byFlag (arm : Nat → TermElabM Term) : CommandElabM Term := do
    let alts ← liftTermElabM <| ctors.toArray.mapIdxM fun k ctor => do
      let c := mkIdent (.mkSimple ctor.getString!)
      `(Lean.Parser.Term.matchAltExpr| | .$c:ident => $(← arm k))
    `(match $e:ident with $alts:matchAlt*)
  let mpDef (cmd : TSyntax `command) : CommandElabM Unit := do
    elabCommand (← `(set_option mp.autoProve false in $cmd:command))
  let mpProve (cmd : TSyntax `command) : CommandElabM Unit := do
    elabCommand (← `(set_option linter.unusedSimpArgs false in $cmd:command))
  let bits := mkIdent `s.bits
  -- the set of one flag
  let body ← byFlag fun k => `(⟨$(numLit (2 ^ k))⟩)
  mpDef (← `(public mp def inline $(name `single):ident ($e : $E)
      ensures ∀ $y:ident, $(← model result) = decide ($y = $e) : $S := $body))
  mpProve (← `(mp prove $(name `single) by
    intro $e:ident
    vcgen [$(name `single):ident]
    all_goals (rename_i h; subst h; exact fun _ => Millipede.Flags.model_single _ _ (by decide) _)))
  -- inserting and erasing a flag set and clear its bit
  let body ← byFlag fun k => `(⟨$bits ||| $(numLit (2 ^ k))⟩)
  mpDef (← `(public mp def inline $(name `insert):ident ($s : $S) ($e : $E)
      ensures ∀ $y:ident, $(← model result) = ($(← model s) || decide ($y = $e)) : $S := $body))
  mpProve (← `(mp prove $(name `insert) by
    intro $s:ident $e:ident
    vcgen [$(name `insert):ident]
    all_goals (rename_i h; subst h; exact fun _ => Millipede.Flags.model_insert $s _ _ (by decide) _)))
  let body ← byFlag fun k => `(⟨$bits &&& $(numLit (2 ^ 64 - 1 - 2 ^ k))⟩)
  mpDef (← `(public mp def inline $(name `erase):ident ($s : $S) ($e : $E)
      ensures ∀ $y:ident, $(← model result) = ($(← model s) && !decide ($y = $e)) : $S := $body))
  mpProve (← `(mp prove $(name `erase) by
    intro $s:ident $e:ident
    vcgen [$(name `erase):ident]
    all_goals (rename_i h; subst h; exact fun _ => Millipede.Flags.model_erase $s _ _ (by decide) _)))
  -- testing a flag tests its bit
  let body ← byFlag fun k => `($bits &&& $(numLit (2 ^ k)) != 0)
  mpDef (← `(public mp def inline $(name `contains):ident ($s : $S) ($e : $E)
      ensures $result = Millipede.Flags.model $s $e : Bool := $body))
  mpProve (← `(mp prove $(name `contains) by
    intro $s:ident $e:ident
    vcgen [$(name `contains):ident]
    all_goals (rename_i h; subst h; exact Millipede.Flags.contains_eq $s _ _ (by decide))))
  -- union and intersection combine the words
  mpDef (← `(public mp def inline $(name `union):ident ($a : $S) ($b : $S)
      ensures ∀ $y:ident, $(← model result) = ($(← model a) || $(← model b)) : $S :=
    ⟨$(mkIdent `a.bits) ||| $(mkIdent `b.bits)⟩))
  mpProve (← `(mp prove $(name `union) by
    intro $a:ident $b:ident
    vcgen [$(name `union):ident]
    all_goals exact Millipede.Flags.model_union $a $b))
  mpDef (← `(public mp def inline $(name `inter):ident ($a : $S) ($b : $S)
      ensures ∀ $y:ident, $(← model result) = ($(← model a) && $(← model b)) : $S :=
    ⟨$(mkIdent `a.bits) &&& $(mkIdent `b.bits)⟩))
  mpProve (← `(mp prove $(name `inter) by
    intro $a:ident $b:ident
    vcgen [$(name `inter):ident]
    all_goals exact Millipede.Flags.model_inter $a $b))

@[command_elab mpFlags]
def elabMpFlags : CommandElab := fun stx =>
  failClosed do
    requireModule stx "mp flags"
    let
      `(
$[$doc?:docComment]?mp flags $setId:ident : $enumId:ident) :=
      stx | throwUnsupportedSyntax
    elabFlagsDecl doc? setId enumId

/-! ## Tables -/

/-- `mp table t : Arr T N := spec` declares a table computed when the module is elaborated. -/
syntax (name := mpTable) (docComment)? "mp " "table " ident " : " term " := " term : command

/-- The elements of the list `e`, each a natural number, as the kernel evaluates them. -/
partial def kernelNats (e : Expr) (acc : Array Nat := #[]) : MetaM (Array Nat) := do
  let whnfK (e : Expr) : MetaM Expr := do
    match Kernel.whnf (← getEnv) {} e with
    | .ok e =>
      pure e
    | .error _ =>
      throwError "the kernel does not evaluate{indentExpr e}"
  let e ← whnfK e
  if e.isAppOfArity ``List.nil 1 then
    return acc
  unless e.isAppOfArity ``List.cons 3 do
    throwError "the entries of a table do not evaluate to a list:{indentExpr e}"
  let head ← whnfK e.appFn!.appArg!
  let some n := head.rawNatLit? <|> head.nat?
    | throwError "an entry of a table does not evaluate to a number:{indentExpr head}"
  kernelNats e.appArg! (acc.push n)

@[command_elab mpTable] def elabMpTable : CommandElab := fun stx => failClosed do
  requireModule stx "mp table"
  let `($[$doc?:docComment]? mp table $id:ident : $ty := $spec) := stx | throwUnsupportedSyntax
  -- the element type and the length, from the elaborated type
  let (elem, n) ← liftTermElabM do
    let tyE ← whnfR (← elabType ty)
    let args := tyE.getAppArgs
    unless (tyE.isAppOfArity ``Millipede.Arr 2 || tyE.isAppOfArity ``Vector 2) do
      throwErrorAt ty "a table is an `Arr T N`"
    let elem ← if args[0]!.isConstOf ``UInt64 then pure ``UInt64
      else if args[0]!.isConstOf ``UInt8 then pure ``UInt8
      else throwErrorAt ty "the entries of a table are `UInt64` or `UInt8`"
    let len ← reduceStatic args[1]!
    let some n := len.nat? <|> len.rawNatLit? | throwErrorAt ty "the length of a table is a number"
    return (elem, n)
  unless 0 < n && n ≤ 65536 do
    throwErrorAt ty "a table has between one and 65536 entries"
  let doc ← doc?.getDM `(docComment| /-- A table computed when its module is elaborated. -/)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $id : $ty := $spec))
  -- entry `i` is `f i` of a specification `Arr.ofFn f`, and entry `i` of any other
  let (i, h) := (mkIdent `i, mkIdent `h)
  let fn? : Option Term := match spec with
    | `(Arr.ofFn $f) | `(Millipede.Arr.ofFn $f) => some f
    | _ => none
  if let some f := fn? then
    elabCommand (← `(
      /-- Entry `i` of the table is the specification at `i`. -/
      public theorem $(mkIdent (id.getId ++ `get)) ($i : Nat) ($h : $i < $(numLit n)) :
          ($id)[$i] = $f $i := Millipede.Arr.getElem_ofFn $f $i $h))
  else
    elabCommand (← `(
      /-- Entry `i` of the table is entry `i` of its specification. -/
      public theorem $(mkIdent (id.getId ++ `get)) ($i : Nat) ($h : $i < $(numLit n)) :
          ($id)[$i] = ($spec : $ty)[$i] := (rfl)))
  -- the entries, as numbers, which the kernel computes from the specification
  let entries ← liftTermElabM do
    let list ← elabTerm (← `(List.map $(mkIdent (elem ++ `toNat)) (Vector.toList $id))) none
    kernelNats (← instantiateMVars list)
  let lits := entries.map numLit
  let u := mkIdent `u
  let result := mkIdent `result
  let make := mkIdent (id.getId ++ `make)
  elabCommand (← `(
    set_option maxRecDepth 100000 in
    set_option mp.autoProve false in
    public mp def $make:ident ($u : Unit) ensures $result = $id : $ty := #v[$lits,*]))
  elabCommand (← `(
    set_option maxRecDepth 100000 in
    mp prove $make by
      intro $u:ident
      vcgen [$make:ident]
      all_goals exact rfl))

@[command_elab mpBitfield]
def elabMpBitfield : CommandElab := fun stx =>
  failClosed do
    requireModule stx "mp bitfield"
    let
      `(
$[$doc?:docComment]?mp bitfield $typeId:ident : $wordId:ident where
$fields*) :=
      stx
      | throwUnsupportedSyntax
    let fields ←
      fields.toList.mapM fun (field : TSyntax ``bitfieldField) =>
          match field with
          | `(bitfieldField| $f:ident : $w:num) => pure (f.getId, w.getNat)
          | _ => throwUnsupportedSyntax
    elabBitfieldDecl stx doc? typeId wordId fields

end Millipede.Meta
