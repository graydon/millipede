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
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- A field of a bitfield declaration: `name : width`. -/
syntax bitfieldField := ident " : " num

/-- `mp bitfield T : C where f : w …` declares a word of type `C`, `UInt8` or `UInt64`, split into
fields from the most significant bit down. -/
syntax (name := mpBitfield) "mp " "bitfield " ident " : " ident " where" (ppLine bitfieldField)+ :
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
def placeFields (ref : Syntax) (size : Nat) (fields : List (Name × Nat)) : CommandElabM (List BitField) := do
  let total := fields.foldl (· + ·.2) 0
  unless total == size do
    throwErrorAt ref "the fields cover {total} bits, but the word has {size}; name every bit, \
      with a field for the bits that are reserved"
  if let some (f, _) := fields.find? (·.2 == 0) then
    throwErrorAt ref "the field `{f}` has no bits"
  unless (fields.map (·.1)).eraseDups.length == fields.length do
    throwErrorAt ref "two fields have the same name"
  let (_, placed) := fields.foldl (init := (size, [])) fun (top, acc) (name, width) =>
    (top - width, acc ++ [{ name, offset := top - width, width }])
  return placed

/-- `getF` or `setF` for the field `f`. -/
def accessorName (verb : String) (field : Name) : Name :=
  let s := field.toString
  .mkSimple (verb ++ s.capitalize)

/-- A numeral. -/
def numLit (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- Declare a bitfield: its structure, the models of its fields, and their getters and setters
with their proofs. -/
def elabBitfieldDecl (ref : Syntax) (typeId : Ident) (wordId : Ident) (fields : List (Name × Nat)) :
    CommandElabM Unit := do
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
  elabCommand (← `(
    /-- A bitfield: one word whose fields `mp bitfield` declares. This is data. -/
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
      mp def inline $getter ($x : $T) ensures $result = $(mkIdent (typeName ++ f.name)) $x :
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
      mp def inline $setter ($x : $T) ($v : UInt64) requires $v < 2 ^ $w ensures $postTerm : $T :=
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

@[command_elab mpBitfield] def elabMpBitfield : CommandElab := fun stx => failClosed do
  requireModule stx "mp bitfield"
  let `(mp bitfield $typeId:ident : $wordId:ident where $fields*) := stx | throwUnsupportedSyntax
  let fields ← fields.toList.mapM fun (field : TSyntax ``bitfieldField) => match field with
    | `(bitfieldField| $f:ident : $w:num) => pure (f.getId, w.getNat)
    | _ => throwUnsupportedSyntax
  elabBitfieldDecl stx typeId wordId fields

end Millipede.Meta
