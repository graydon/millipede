module

public import Millipede.Meta.Command
public meta import Millipede.Meta.Command
public meta import Millipede.Meta.Check

/-!
# Declarative binary codecs

`mp codec Name where ...` declares a record `Name` together with its pure specification
(`Name.wf`, `Name.byteLen`, `Name.parseSpec`, `Name.encodeSpec`), a round-trip theorem
`Name.parseSpec_encodeSpec`, and verified `Name.decode` and `Name.encode` functions over
`Reader UInt8` and `Writer UInt8`.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- An item in an `mp codec` declaration: `tag <literal>` or `name : type`. -/
syntax codecFieldTail := " : " ident

syntax codecTagTail := term:max

syntax codecItem := ident (codecFieldTail <|> codecTagTail)

def assertIntro (name : Name) (pf : Expr) (clear? : Option FVarId := none) :
    Lean.Elab.Tactic.TacticM Unit := do
  let ty ← inferType pf
  Lean.Elab.Tactic.liftMetaTactic fun mvarId => do
      let (_, mvarId') ← (← mvarId.assert name ty pf).intro1P
      if let some fv := clear? then
        return [←
              (try
                  mvarId'.clear fv
                catch _ =>
                  pure mvarId')]
      return [mvarId']

elab "mp_window_inside" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let mut idx := 0
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        if decl.type.isAppOf ``Millipede.Window then
          assertIntro (.mkSimple s!"_win_in_{idx}")
              (← mkAppM ``Millipede.Window.inside #[decl.toExpr])
          idx := idx + 1
        else if decl.type.isAppOf ``Millipede.Slice then
          assertIntro (.mkSimple s!"_slice_bnd_{idx}")
              (← mkAppM ``Millipede.Slice.bounded #[decl.toExpr])
          idx := idx + 1

def dropOneTail (decl : LocalDecl) (lhs rhs : Expr) (name : Name) : Lean.Elab.Tactic.TacticM Bool :=
  do
  let rhsArgs := rhs.getAppArgs
  if rhsArgs.size == 3 && !rhsArgs[2]!.isAppOf ``List.cons then
    let fDrop ←
      withLocalDeclD `l (← inferType rhs) fun l => do
          mkLambdaFVars #[l] (← mkAppM ``List.drop #[mkNatLit 1, l])
    let pfDrop ← mkAppM ``congrArg #[fDrop, ← mkAppM ``Eq.symm #[decl.toExpr]]
    let tyDrop ← mkEq rhsArgs[2]! (← mkAppM ``List.drop #[mkNatLit 1, lhs])
    assertIntro name (← mkExpectedTypeHint pfDrop tyDrop) decl.fvarId
    return true
  return false

elab "mp_slice_hyps" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let mut idx := 0
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        if let some (_, lhs, rhs) := decl.type.eq? then
          if rhs.isAppOf ``List.cons || rhs.isAppOf ``List.drop then
            let pf ←
              withLocalDeclD `l (← inferType rhs) fun l => do
                  mkAppM ``congrArg
                      #[← mkLambdaFVars #[l] (← mkAppM ``List.length #[l]), decl.toExpr]
            assertIntro (.mkSimple s!"_len_eq_{idx}") pf
            idx := idx + 1
            if ← dropOneTail decl lhs rhs (.mkSimple s!"_drop_eq_{idx}") then
              idx := idx + 1
        else if decl.type.isAppOfArity ``ite 5 then
          let args := decl.type.getAppArgs
          if args[1]!.isAppOfArity ``And 2 then
            if let (some (_, wLo, _), some (_, xL, dL)) :=
                (args[1]!.appFn!.appArg!.eq?, args[3]!.eq?) then
              if
                  wLo.isAppOf ``Millipede.Window.lo && xL.isAppOf ``Millipede.Slice.toList &&
                    dL.isAppOf ``Millipede.Slice.toList then
                try
                  let pf ←
                    mkAppM `Millipede.Lib.Codec.slice_sub_eq_rest_simp
                        #[dL.appArg!, xL.appArg!, wLo.appArg!, decl.toExpr]
                  assertIntro (.mkSimple s!"_sub_rest_{idx}") pf
                  idx := idx + 1
                catch _ =>
                  pure ()

elab "mp_rw_sub_rest" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    for decl in ← getLCtx do
      if !decl.isImplementationDetail && decl.userName.toString.startsWith "_sub_rest_" then
        try
          Lean.Elab.Tactic.evalTactic (← `(tactic| rw [$(mkIdent decl.userName):ident]))
        catch _ =>
          pure ()

elab "mp_rw_tails" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let mut idx := 0
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        if let some (_, lhs, rhs) := decl.type.consumeMData.eq? then
          let rhs := rhs.consumeMData
          if rhs.isAppOf ``List.cons then
            if ← dropOneTail decl lhs rhs (.mkSimple s!"_tail_drop_{idx}") then
              idx := idx + 1

/-- `mp codec Name where ...` declares a binary record, its pure parser/formatter specification,
its round-trip theorem, and verified `decode` / `encode` functions. -/
syntax (name := mpCodec) (docComment)? (Parser.Command.visibility)? "mp " &"codec " ident " where"
  (ppLine codecItem)+ : command

/-- Supported scalar field kinds in `mp codec`. -/
inductive CodecKind where
  | u8
  | be2
  | le2
  | be4
  | le4
  | be8
  | le8
  deriving DecidableEq

/-- A parsed item of an `mp codec` declaration. -/
inductive CodecItem where
  | tag (stx : Term) (bytes : List Nat)
  | field (id : Ident) (kind : CodecKind)

def CodecKind.ofIdent (id : Ident) : CommandElabM CodecKind :=
  match id.getId with
  | `u8 => pure .u8
  | `be2 => pure .be2
  | `le2 => pure .le2
  | `be4 => pure .be4
  | `le4 => pure .le4
  | `be8 => pure .be8
  | `le8 => pure .le8
  | other =>
    throwErrorAt id
      "unsupported codec field type `{other}`; expected u8, be2, le2, be4, le4, be8, or le8"

def CodecKind.byteLen : CodecKind → Nat
  | .u8 => 1
  | .be2 | .le2 => 2
  | .be4 | .le4 => 4
  | .be8 | .le8 => 8

def CodecKind.leanTy : CodecKind → Term
  | .u8 => mkIdent `UInt8
  | _ => mkIdent `UInt64

def CodecKind.boundPow? : CodecKind → Option Nat
  | .be2 | .le2 => some 16
  | .be4 | .le4 => some 32
  | _ => none

def CodecKind.parserName : CodecKind → String
  | .u8 => "u8"
  | .be2 => "be2"
  | .le2 => "le2"
  | .be4 => "be4"
  | .le4 => "le4"
  | .be8 => "be8"
  | .le8 => "le8"

def CodecKind.codecSuffix : CodecKind → String
  | .u8 => "U8"
  | .be2 => "BE2"
  | .le2 => "LE2"
  | .be4 => "BE4"
  | .le4 => "LE4"
  | .be8 => "BE8"
  | .le8 => "LE8"

def CodecKind.parserConst (k : CodecKind) : Name :=
  `Millipede.Lib.Parser ++ .mkSimple k.parserName

def CodecKind.eqSomeThm (k : CodecKind) : Name :=
  `Millipede.Lib.Parser ++ .mkSimple (k.parserName ++ "_eq_some")

def CodecKind.encodeThm (k : CodecKind) : Name :=
  if k == .u8 then `Millipede.Lib.Parser.u8_cons
  else `Millipede.Lib.Parser ++ .mkSimple (k.parserName ++ "_encode")

def CodecKind.readFn (k : CodecKind) : Name :=
  `Millipede.Lib.Codec ++ .mkSimple ("read" ++ k.codecSuffix)

def CodecKind.writeFn (k : CodecKind) : Name :=
  `Millipede.Lib.Codec ++ .mkSimple ("write" ++ k.codecSuffix)

def CodecItem.byteLen : CodecItem → Nat
  | .tag _ bs => bs.length
  | .field _ k => k.byteLen

def CodecItem.byteListTerm (bytes : List Nat) : MacroM Term := do
  let elems ←
    bytes.toArray.mapM fun b => do
        let lit := Syntax.mkNumLit (toString b)
        `(($lit : UInt8))
  `([$elems,*])

def CodecItem.fmtTerm (vId : Ident) : CodecItem → MacroM Term
  | .tag _ bytes => do
    `($(mkCIdent `Millipede.Lib.Parser.fmtTag) $(← byteListTerm bytes) ())
  | .field fId k =>
    let fld : Term := mkIdent (vId.getId ++ fId.getId)
    let (fmtU8, fmtBE, fmtLE) :=
      (mkCIdent `Millipede.Lib.Parser.fmtU8, mkCIdent `Millipede.Lib.Parser.fmtBE,
        mkCIdent `Millipede.Lib.Parser.fmtLE)
    match k with
    | .u8 => `($fmtU8 $fld)
    | .be2 => `($fmtBE 2 ($fld).toNat)
    | .le2 => `($fmtLE 2 ($fld).toNat)
    | .be4 => `($fmtBE 4 ($fld).toNat)
    | .le4 => `($fmtLE 4 ($fld).toNat)
    | .be8 => `($fmtBE 8 ($fld).toNat)
    | .le8 => `($fmtLE 8 ($fld).toNat)

def parseCodecItems (items : Array (TSyntax ``codecItem)) : CommandElabM (Array CodecItem) := do
  let mut seen : NameSet := {}
  let mut out : Array CodecItem := #[]
  for item in items do
    let head : Ident := ⟨item.raw[0]⟩
    let tail := item.raw[1]
    if tail.isOfKind ``codecTagTail then
      unless head.getId == `tag do
        throwErrorAt head "expected `tag <literal>` or `{head.getId} : <type>`"
      let lit : Term := ⟨tail[0]⟩
      match literalBytes? lit with
      | .ok (some bytes) => out := out.push (.tag lit bytes)
      | .ok none => throwErrorAt lit "expected a string, `#b\"...\"`, or `#x\"...\"` byte literal"
      | .error (ref, msg) => throwErrorAt ref msg
    else if tail.isOfKind ``codecFieldTail then
      let tyId : Ident := ⟨tail[1]⟩
      if seen.contains head.getId then
        throwErrorAt head "duplicate codec field `{head.getId}`"
      seen := seen.insert head.getId
      out := out.push (.field head (← CodecKind.ofIdent tyId))
    else
      throwUnsupportedSyntax
  return out

def checkCodecImports (ref : Syntax) (items : Array CodecItem) : CommandElabM Unit := do
  let env ← getEnv
  let mut req : Array Name :=
    #[`Millipede.Lib.Parser.Parser, `Millipede.Lib.Parser.Format, `Millipede.Lib.Parser.pureP,
      `Millipede.Lib.Parser.bindP, `Millipede.Lib.Parser.seqRightP,
      `Millipede.Lib.Codec.slice_le_max, `Millipede.Lib.Codec.window_rest_eq]
  for item in items do
    match item with
    | .tag _ _ =>
      req :=
        req ++
          #[`Millipede.Lib.Parser.tag, `Millipede.Lib.Parser.fmtTag,
            `Millipede.Lib.Parser.tag_append, `Millipede.Lib.Parser.tag_eq_some,
            `Millipede.Lib.Codec.expectTag, `Millipede.Lib.Codec.writeBytes]
    | .field _ k =>
      req :=
        req ++
          #[k.parserConst, k.eqSomeThm, k.encodeThm, k.readFn, k.writeFn,
            if k == .u8 then `Millipede.Lib.Parser.fmtU8
            else
              if k == .be2 || k == .be4 || k == .be8 then `Millipede.Lib.Parser.fmtBE
              else `Millipede.Lib.Parser.fmtLE]
  for c in req do
    unless env.contains c do
      throwErrorAt ref "`mp codec` requires `{c}`; import `Millipede.Lib.Parser` and `Millipede.Lib.Codec`"

def mkParseSpec (structId : Ident) (items : List CodecItem) (fields : List (Ident × CodecKind)) :
    MacroM Term := do
  let pureP := mkCIdent `Millipede.Lib.Parser.pureP
  let bindP := mkCIdent `Millipede.Lib.Parser.bindP
  let seqRightP := mkCIdent `Millipede.Lib.Parser.seqRightP
  let tagP := mkCIdent `Millipede.Lib.Parser.tag
  let rec go : List CodecItem → MacroM Term
    | [] => do
      let args ←
        fields.toArray.mapM fun (fId, k) =>
            if k == .u8 then pure (fId : Term) else `(UInt64.ofNat $fId)
      `($pureP (⟨$args,*⟩ : $structId))
    | .tag _ bytes :: rest => do
      let bs ← CodecItem.byteListTerm bytes
      `($seqRightP ($tagP $bs) $(← go rest))
    | .field fId k :: rest => do
      let tail ← go rest
      `($bindP $(mkCIdent k.parserConst) fun $fId => $tail)
  go items

def mkDecodeBody (items : List CodecItem) (fields : List (Ident × CodecKind))
    (rId byteLenId : Ident) : MacroM Term := do
  let expectTag := mkCIdent `Millipede.Lib.Codec.expectTag
  let subId := mkIdent `sub
  let sId := mkIdent `s
  let restSliceId := mkIdent (rId.getId ++ `restSlice)
  let readerId := mkIdent (sId.getId ++ `reader)
  let advId := mkIdent (rId.getId ++ `advance)
  let rec go : List CodecItem → MacroM (Array (TSyntax ``Lean.Parser.Term.doSeqItem))
    | [] => do
      let advCall ← `($advId $byteLenId)
      let args : Array Term := fields.toArray.map fun (fId, _) => (fId : Term)
      return #[← `(Lean.Parser.Term.doSeqItem| $advCall:term),
          ← `(Lean.Parser.Term.doSeqItem| return ok ⟨$args,*⟩)]
    | item :: rest => do
      let call ←
        match item with
        | .tag lit _ =>
          `($expectTag (&mut $subId) (&$lit))
        | .field _ k =>
          let fn := mkCIdent k.readFn;
          `($fn (&mut $subId))
      let pat : Term ←
        match item with
        | .tag _ _ =>
          `(_)
        | .field fId _ =>
          pure (fId : Term)
      let tail ← go rest
      return #[←
            `(Lean.Parser.Term.doSeqItem| match $call:term with | err _ => return err () | ok $pat => $[$tail]*)]
  let rest ← go items
  `(do
      let $sId :=$restSliceId:term;
      let mut $subId :=$readerId:term; $[$rest]*)

def mkEncodeBody (items : List CodecItem) (wId vId : Ident) : MacroM Term := do
  let writeBytes := mkCIdent `Millipede.Lib.Codec.writeBytes
  let stmts ←
    items.toArray.mapM fun
        | .tag lit _ => do
          let call ← `($writeBytes (&mut $wId) (&$lit))
          `(Lean.Parser.Term.doSeqItem| $call:term)
        | .field fId k => do
          let (fn, fld) := (mkCIdent k.writeFn, mkIdent (vId.getId ++ fId.getId))
          let call ← `($fn (&mut $wId) $fld)
          `(Lean.Parser.Term.doSeqItem| $call:term)
  `(do $stmts*)

def elabCodecDecl (doc? : Option (TSyntax ``Lean.Parser.Command.docComment)) (isPublic : Bool)
    (id : Ident) (items : Array CodecItem) : CommandElabM Unit := do
  let elabVis (pubCmd privCmd : MacroM (TSyntax `command)) : CommandElabM Unit := do
    elabCommand (← liftMacroM (if isPublic then pubCmd else privCmd))
  let fields := items.toList.filterMap fun | .field fId k => some (fId, k) | .tag _ _ => none
  let totalLen := items.foldl (init := 0) (· + ·.byteLen)
  let structFields ← fields.toArray.mapM fun (fId, k) =>
    `(Lean.Parser.Command.structExplicitBinder| ($fId:ident : $(k.leanTy)))
  let doc ← doc?.getDM `(docComment| /-- Binary codec structure. -/)
  elabVis
    `($doc:docComment public structure $id:ident where $[$structFields:structExplicitBinder]* deriving Millipede.Data, DecidableEq, Repr)
    `($doc:docComment structure $id:ident where $[$structFields:structExplicitBinder]* deriving Millipede.Data, DecidableEq, Repr)
  let name (suffix : Name) := mkIdent (id.getId ++ suffix)
  let (wfId, byteLenId, parseSpecId, encodeSpecId, rtId, decodeId, encodeId) :=
    (name `wf, name `byteLen, name `parseSpec, name `encodeSpec, name `parseSpec_encodeSpec, name `decode, name `encode)
  let (vId, restId, rId, wId, resultId) := (mkIdent `v, mkIdent `rest, mkIdent `r, mkIdent `w, mkIdent `result)
  let (rBytes, r'Bytes, wBytes, w'Bytes, wPos, w'Pos, wEnd, w'End) :=
    (mkIdent `r.bytes, mkIdent `r'.bytes, mkIdent `w.bytes, mkIdent `w'.bytes,
     mkIdent `w.pos, mkIdent `w'.pos, mkIdent `w.end, mkIdent `w'.end)
  let bounds := fields.filterMap fun (fId, k) => k.boundPow?.map fun p => (fId, p)
  let wfBody ← liftMacroM do
    let conjs ← bounds.toArray.mapM fun (fId, p) =>
      `($(mkIdent (vId.getId ++ fId.getId)) < 2 ^ $(Syntax.mkNumLit (toString p)))
    match conjs.toList with
    | [] => `(True) | [c] => pure c | c :: cs => cs.foldlM (init := c) fun acc x => `($acc ∧ $x)
  elabVis `(@[expose] public def $wfId:ident ($vId : $id) : Prop := $wfBody)
    `(def $wfId:ident ($vId : $id) : Prop := $wfBody)
  let lenLit := Syntax.mkNumLit (toString totalLen)
  elabVis `(public abbrev $byteLenId:ident : Nat := $lenLit) `(abbrev $byteLenId:ident : Nat := $lenLit)
  let parseBody ← liftMacroM (mkParseSpec id items.toList fields)
  let parserTy := mkCIdent `Millipede.Lib.Parser.Parser
  elabVis `(@[expose] public def $parseSpecId:ident : $parserTy $id := $parseBody)
    `(def $parseSpecId:ident : $parserTy $id := $parseBody)
  let encodeBody ← liftMacroM do
    let chunks ← items.mapM (CodecItem.fmtTerm vId)
    match chunks.toList.reverse with
    | [] => `([]) | last :: revInit => revInit.foldlM (init := last) fun acc c => `($c ++ $acc)
  let fmtTy := mkCIdent `Millipede.Lib.Parser.Format
  elabVis `(@[expose] public def $encodeSpecId:ident : $fmtTy $id := fun $vId => $encodeBody)
    `(def $encodeSpecId:ident : $fmtTy $id := fun $vId => $encodeBody)
  -- `parseSpec_encodeSpec`
  let pId (n : Name) := mkCIdent (`Millipede.Lib.Parser ++ n)
  let (seqRightP, tagAppend, bindP, pureP, fmtTag, fmtU8, u8Cons) :=
    (pId `seqRightP, pId `tag_append, pId `bindP, pId `pureP, pId `fmtTag, pId `fmtU8, pId `u8_cons)
  let (listAppendAssoc, listConsAppend, listNilAppend, u64OfNatToNat, u64LtIff) :=
    (mkCIdent `List.append_assoc, mkCIdent `List.cons_append, mkCIdent `List.nil_append,
     mkCIdent `UInt64.ofNat_toNat, mkCIdent `UInt64.lt_iff_toNat_lt)
  let stepTacs ← items.mapM fun
    | .tag _ _ =>
      `(tactic| ((try simp only [$seqRightP:term, $fmtTag:term, $listNilAppend:term]); rw [$tagAppend:term]; (try dsimp only)))
    | .field _ k =>
      let encThm := mkCIdent k.encodeThm
      if k == .u8 then
        `(tactic| ((try simp only [$bindP:term, $fmtU8:term, $listNilAppend:term, $listConsAppend:term]); rw [$u8Cons:term]; (try dsimp only)))
      else if k == .be8 || k == .le8 then
        `(tactic| ((try simp only [$bindP:term, $listNilAppend:term]); rw [$encThm:term _ (UInt64.toNat_lt_size _) _]; (try dsimp only)))
      else
        `(tactic| ((try simp only [$bindP:term, $listNilAppend:term]); rw [$encThm:term _ (by omega) _]; (try dsimp only)))
  let rtBody ← `(tacticSeq|
    have hpow16 : ((2 : UInt64) ^ 16).toNat = 2 ^ 16 := by decide
    have hpow32 : ((2 : UInt64) ^ 32).toNat = 2 ^ 32 := by decide
    cases $vId:term
    dsimp only [$parseSpecId:term, $encodeSpecId:term, $wfId:term] at *
    try simp only [$u64LtIff:term, hpow16, hpow32] at h
    mp_split_hyps
    try simp only [$listAppendAssoc:term, $listConsAppend:term, $listNilAppend:term]
    $[$stepTacs]*
    simp only [$pureP:term, $u64OfNatToNat:term])
  elabVis
    `(public theorem $rtId:ident ($vId : $id) (h : $wfId $vId) ($restId : List UInt8) :
        $parseSpecId ($encodeSpecId $vId ++ $restId) = some ($vId, $restId) := by $rtBody)
    `(theorem $rtId:ident ($vId : $id) (h : $wfId $vId) ($restId : List UInt8) :
        $parseSpecId ($encodeSpecId $vId ++ $restId) = some ($vId, $restId) := by $rtBody)
  -- `decode`
  let decodeBody ← liftMacroM (mkDecodeBody items.toList fields rId byteLenId)
  elabVis
    `(set_option mp.autoProve false in public mp def atomic $decodeId:ident ($rId : &mut Reader UInt8) ensures
        (∀ $vId, $resultId = ok $vId → $parseSpecId $rBytes = some ($vId, $r'Bytes) ∧ $wfId $vId) ∧
        ($resultId = err () → $parseSpecId $rBytes = none) : Result Unit $id := $decodeBody)
    `(set_option mp.autoProve false in mp def atomic $decodeId:ident ($rId : &mut Reader UInt8) ensures
        (∀ $vId, $resultId = ok $vId → $parseSpecId $rBytes = some ($vId, $r'Bytes) ∧ $wfId $vId) ∧
        ($resultId = err () → $parseSpecId $rBytes = none) : Result Unit $id := $decodeBody)
  let readSpecs : Array Term := items.toList.flatMap (fun
    | .tag _ _ => [mkCIdent `Millipede.Lib.Codec.expectTag.Pre, mkCIdent `Millipede.Lib.Codec.expectTag.Post]
    | .field _ k => [mkCIdent (k.readFn ++ `Pre), mkCIdent (k.readFn ++ `Post)]) |>.toArray
  let readPosts : Array Term := items.toList.filterMap (fun
    | .tag _ _ => some (mkCIdent `Millipede.Lib.Codec.expectTag.Post)
    | .field _ k => some (mkCIdent (k.readFn ++ `Post))) |>.toArray
  let eqSomeThms : Array Term := items.toList.filterMap (fun
    | .tag _ _ => some (pId `tag_eq_some) | .field _ k => some (mkCIdent k.eqSomeThm)) |>.toArray
  let (decodePre, decodePost, sliceToListOfVec, sizeMaxEq, isPrefixOfIffTake) :=
    (name (`decode ++ `Pre), name (`decode ++ `Post), mkCIdent `Millipede.Slice.toList_ofVector,
     mkCIdent `Millipede.sizeMax_eq, pId `isPrefixOf_iff_take)
  elabCommand (← `(mp prove $decodeId:ident by
    mp_vcgen
    all_goals try exact trivial
    all_goals try exact PUnit.unit
    all_goals try (
      fail_if_success unfold $decodePost:ident
      try subst_vars
      try simp only [$decodePre:term, $[$readSpecs:term],*,
        Window.start_lo, Window.start_hi, Window.lo, Window.hi, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
        Scalar.toNat, Scalar.toNat_usize, Scalar.bound, Scalar.bound_usize, id_eq, $sizeMaxEq:term,
        Slice.toList_toVector, $sliceToListOfVec:term, Vector.toList_mk, and_self, ↓reduceIte,
        not_true_eq_false, not_and, true_implies, Result.ok.injEq, forall_eq',
        $[$eqSomeThms:term],*, $isPrefixOfIffTake:term] at *
      mp_window_inside
      mp_split_hyps
      mp_slice_hyps
      mp_rw_sub_rest
      try simp only [Window.rest, List.length_cons, List.length_nil, List.length_drop, List.length_take, $sizeMaxEq:term] at *
      first
      | ((repeat' apply And.intro) <;> (first | exact trivial | omega))
      | (exfalso; omega)
      | omega)
    all_goals try unfold $decodePost:ident
    all_goals try (first
      | (refine ⟨⟨(fun _ h => nomatch h), fun _ => ?_⟩, fun _ _ => rfl⟩)
      | (refine ⟨⟨fun hdr h => ?_, fun h => nomatch h⟩, fun _ h => nomatch h⟩; injection h with h'; subst h'))
    all_goals try simp only [$[$readPosts:term],*, Window.start_lo, Window.start_hi, Window.lo, Window.hi,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, Slice.toList_toVector, $sliceToListOfVec:term, Vector.toList_mk, and_self, ↓reduceIte] at *
    all_goals mp_split_hyps
    all_goals try cases ‹PUnit›
    all_goals try subst_vars
    all_goals mp_slice_hyps
    all_goals try simp only [true_implies, Result.ok.injEq, Result.err.injEq, forall_eq'] at *
    all_goals try simp only [$parseSpecId:term, $seqRightP:term, $bindP:term, $pureP:term, $u64OfNatToNat:term]
    all_goals try simp_all only [Nat.sub_zero, Nat.add_zero, Window.rest, List.drop_zero, List.take_take, Nat.min_self, $u64OfNatToNat:term]
    all_goals (
      mp_split_hyps
      refine ⟨?_, by simp_all only [$wfId:term, and_self]⟩
      simp only [$[$eqSomeThms:term],*, $isPrefixOfIffTake:term] at *
      mp_split_hyps
      mp_rw_tails
      simp_all only []
      try simp only [List.drop_drop, List.drop_take, List.length_cons, List.length_nil]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      try (congr 1 <;> first | exact (by omega) | (congr 1 <;> first | exact (by omega) | rfl)))))
  -- `encode`
  let encodeBodyMp ← liftMacroM (mkEncodeBody items.toList wId vId)
  elabVis
    `(set_option mp.autoProve false in public mp def $encodeId:ident ($wId : &mut Writer UInt8) ($vId : &$id) requires
        $wfId $vId ∧ $wPos + $byteLenId ≤ $wEnd ensures
        $w'Bytes = $wBytes ++ $encodeSpecId $vId ∧ $w'Pos = $wPos + $byteLenId ∧ $w'End = $wEnd : Unit := $encodeBodyMp)
    `(set_option mp.autoProve false in mp def $encodeId:ident ($wId : &mut Writer UInt8) ($vId : &$id) requires
        $wfId $vId ∧ $wPos + $byteLenId ≤ $wEnd ensures
        $w'Bytes = $wBytes ++ $encodeSpecId $vId ∧ $w'Pos = $wPos + $byteLenId ∧ $w'End = $wEnd : Unit := $encodeBodyMp)
  let encodePre := name (`encode ++ `Pre)
  let encodePost := name (`encode ++ `Post)
  let writeSpecs : Array Term := items.toList.flatMap (fun
    | .tag _ _ => [mkCIdent `Millipede.Lib.Codec.writeBytes.Pre, mkCIdent `Millipede.Lib.Codec.writeBytes.Post]
    | .field _ k => [mkCIdent (k.writeFn ++ `Pre), mkCIdent (k.writeFn ++ `Post)]) |>.toArray
  let writtenConst := mkCIdent `Millipede.written
  let u8OfNatToNat := mkCIdent `UInt8.ofNat_toNat
  elabCommand (← `(mp prove $encodeId:ident by
    have hpow16 : ((2 : UInt64) ^ 16).toNat = 2 ^ 16 := by decide
    have hpow32 : ((2 : UInt64) ^ 32).toNat = 2 ^ 32 := by decide
    mp_vcgen
    all_goals try exact trivial
    all_goals try simp only [$encodePre:term, $wfId:term, $byteLenId:term, $[$writeSpecs:term],*,
      $u64LtIff:term, hpow16, hpow32, Window.pos, Window.end, Window.lo, Window.hi, Window.start_lo, Window.start_hi,
      Slice.len, Slice.toList_toVector, $sliceToListOfVec:term, Vector.length_toList, Vector.toList_mk,
      List.length_cons, List.length_nil, Scalar.toNat, Scalar.bound, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      $sizeMaxEq:term, and_self, ↓reduceIte] at *
    all_goals try (
      fail_if_success unfold $encodePost:ident
      mp_split_hyps
      try simp_all only [Vector.toList_mk, Vector.length_toList, $sizeMaxEq:term, List.length_cons, List.length_nil]
      (repeat' apply And.intro) <;>
        (first | omega | (mp_window_inside; try simp only [$sizeMaxEq:term] at *; omega)))
    all_goals try unfold $encodePost:ident
    all_goals (
      mp_split_hyps
      try simp only [$encodePost:term, $encodeSpecId:term, $fmtTag:term, $fmtU8:term, $listAppendAssoc:term,
        $listConsAppend:term, $listNilAppend:term, $writtenConst:term, $u8OfNatToNat:term, Vector.toList_mk,
        Vector.length_toList, Window.pos] at *
      try simp_all only [Vector.length_toList, $sizeMaxEq:term, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil, and_self, true_and, and_true]
      try omega)))

@[command_elab mpCodec]
def elabMpCodec : CommandElab := fun stx =>
  failClosed do
    requireModule stx "mp codec"
    liftCoreM (refuseTacticBlocks stx "mp codec")
    let
      `(
$[$doc?:docComment]?$[$vis?:visibility]?mp codec $id:ident where
$items:codecItem*) :=
      stx
      | throwUnsupportedSyntax
    let isPublic ← isPublicDecl vis? id
    let parsed ← parseCodecItems items
    checkCodecImports stx parsed
    elabCodecDecl doc? isPublic id parsed

end Millipede.Meta
