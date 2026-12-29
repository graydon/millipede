module

public import Millipede.Meta.Unit
public import Millipede.Link.ProgramBridge
public meta import Millipede.Meta.Unit
public meta import Millipede.Link.ProgramBridge

/-!
# Core value surjectivity for program roots

`DataSurj α` witnesses that every Core value admitted at `Data.ty α` is the encoding of some Lean
value of type `α`. The instances cover scalars, pairs, arrays, and results, and
`proveRootSurj` synthesizes surjectivity proofs recursively for derived structures and enums so
that `Millipede.Meta.ProgramObligations` can lift Lean invariants over a program's root to Core.
-/

namespace Millipede.Meta

open Millipede.Core

/-- Typeclass witnessing that every Core value admitted at `Data.ty α` comes from some Lean value
of type `α` via `Data.toVal`. This is proof-only evidence. -/
public class DataSurj (α : Type) [Data α] : Prop where
  /-- witness a Lean value `a : α` whose encoding equals an admitted Core value `v` -/
  surj :
    ∀ {width : Width} {v : Val}, Ty.admits width (Data.ty α) v = true → ∃ a : α, Data.toVal a = v

/-- Build a `DataSurj` instance for a scalar type whose Core type is `.scalar s`. -/
private theorem DataSurj.ofScalar {α : Type} [Data α] {s : Core.Scalar}
    (hty : Data.ty α = .scalar s)
    (mk : ∀ (w : Width) (n : Nat), n < s.size w → ∃ a : α, Data.toVal a = .scalar s n) : DataSurj α
    where
  surj {w v} h := by
    rw [hty] at h
    cases v with
    | scalar s'
      n =>
      simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rw [← h.1]
      exact mk w n h.2
    | _ => simp [Ty.admits] at h

public instance : DataSurj Unit where
  surj {width v} h := by
    cases v <;> simp [Data.ty, Ty.admits] at h
    exact ⟨(), Data.toVal_unit ()⟩

public instance : DataSurj Bool :=
  DataSurj.ofScalar rfl fun _ n hlt =>
    match n, hlt with
    | 0, _ => ⟨false, rfl⟩
    | 1, _ => ⟨true, rfl⟩
    | _ + 2, hlt => absurd hlt (by simp [Scalar.size])

public instance : DataSurj UInt8 :=
  DataSurj.ofScalar rfl fun _ n hlt =>
    ⟨UInt8.ofNat n, by
      simp [Data.toVal, Val.u8, Nat.mod_eq_of_lt (by simpa [Scalar.size] using hlt)]⟩

public instance : DataSurj UInt32 :=
  DataSurj.ofScalar rfl fun _ n hlt =>
    ⟨UInt32.ofNat n, by simp [Data.toVal, Nat.mod_eq_of_lt (by simpa [Scalar.size] using hlt)]⟩

public instance : DataSurj UInt64 :=
  DataSurj.ofScalar rfl fun _ n hlt =>
    ⟨UInt64.ofNat n, by
      simp [Data.toVal, Val.u64, Nat.mod_eq_of_lt (by simpa [Scalar.size] using hlt)]⟩

public instance : DataSurj Int32 :=
  DataSurj.ofScalar rfl fun _ n hlt =>
    ⟨Int32.ofBitVec (BitVec.ofNat 32 n), by
      simp [Data.toVal, Nat.mod_eq_of_lt (by simpa [Scalar.size] using hlt)]⟩

public instance : DataSurj Int64 :=
  DataSurj.ofScalar rfl fun _ n hlt =>
    ⟨Int64.ofBitVec (BitVec.ofNat 64 n), by
      simp [Data.toVal, Val.i64, Nat.mod_eq_of_lt (by simpa [Scalar.size] using hlt)]⟩

public instance : DataSurj usize :=
  DataSurj.ofScalar rfl fun _ n _ => ⟨n, rfl⟩

public instance {α β : Type} [Data α] [Data β] [DataSurj α] [DataSurj β] : DataSurj (α × β) where
  surj {width v} h := by
    cases v with
    | agg vs =>
      rcases vs with _ | ⟨a, _ | ⟨b, _ | rest⟩⟩
      · simp [Data.ty, Ty.admits, TyList.admitsAll] at h
      · simp [Data.ty, Ty.admits, TyList.admitsAll] at h
      · simp only [Data.ty, Ty.admits, TyList.admitsAll, Bool.and_eq_true] at h
        obtain ⟨xa, ha⟩ := DataSurj.surj h.1
        obtain ⟨xb, hb⟩ := DataSurj.surj h.2.1
        exact ⟨(xa, xb), by simp [Data.toVal, ha, hb]⟩
      · simp [Data.ty, Ty.admits, TyList.admitsAll] at h
    | _ => simp [Data.ty, Ty.admits] at h

/-- Surjectivity of `Vector.toList.map Data.toVal` over admitted Core element lists. -/
private theorem vec_surj {α : Type} [Data α] [DataSurj α] {width : Width} :
    ∀ {n : Nat} {vs : List Val},
      vs.length = n →
        vs.all (Ty.admits width (Data.ty α)) = true →
        ∃ xs : Vector α n, xs.toList.map Data.toVal = vs
  | 0, [], _, _ => ⟨#v[], rfl⟩
  | n + 1, v :: vs, hlen, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨x, hx⟩ := DataSurj.surj hall.1
    obtain ⟨xs, hxs⟩ := vec_surj (Nat.succ.inj hlen) hall.2
    have hsz : (#[x] ++ xs.toArray).size = n + 1 := by
      simp
      omega
    exact ⟨⟨#[x] ++ xs.toArray, hsz⟩, by simpa [Vector.toList, hx] using hxs⟩
  | 0, _ :: _, hlen, _ | _ + 1, [], hlen, _ => by simp at hlen

public instance {α : Type} {n : Nat} [Data α] [DataSurj α] : DataSurj (Arr α n) where
  surj {width v} h := by
    cases v with
    | agg vs =>
      simp only [Data.ty, Ty.admits, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨xs, hxs⟩ := vec_surj (α := α) h.1 h.2
      exact ⟨xs, by rw [Data.toVal_arr, hxs]⟩
    | _ => simp [Data.ty, Ty.admits] at h

public instance {ε α : Type} [Data ε] [Data α] [DataSurj ε] [DataSurj α] :
    DataSurj (Result ε α) where
  surj {width v} h := by
    cases v with
    | enum tag payload =>
      rcases tag with _ | _ | tag
      · obtain ⟨a, ha⟩ := DataSurj.surj (α := α) h
        exact ⟨Result.ok a, by simp [Data.toVal, Val.ok, ha]⟩
      · obtain ⟨e, he⟩ := DataSurj.surj (α := ε) h
        exact ⟨Result.err e, by simp [Data.toVal, Val.err, he]⟩
      · simp [Data.ty, Ty.result, Ty.admits, TyList.admitsAt] at h
    | _ => simp [Data.ty, Ty.result, Ty.admits] at h

end Millipede.Meta

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Term Meta
open Millipede.Core

/-- Elaborate an `MTy` into its Lean `Type` expression. -/
def mtyLeanExpr (ty : MTy) : TermElabM Expr := do
  Term.elabType (← ty.lean)

/-- Build the surjectivity proposition
`∀ w v, Core.Ty.admits w coreTy v = true → ∃ a, Data.toVal a = v`. -/
def mkSurjGoalTy (tyLean dataInst coreTy : Expr) : TermElabM Expr :=
  withLocalDeclD `__mp_w (tc ``Core.Width) fun w =>
    withLocalDeclD `__mp_v (tc ``Core.Val) fun v => do
      let hTy ← mkEq (mkApp3 (tc ``Core.Ty.admits) w coreTy v) (tc ``Bool.true)
      let exPred ←
        withLocalDeclD `__mp_a tyLean fun a => do
            mkLambdaFVars #[a] (← mkEq (mkApp3 (tc ``Data.toVal) tyLean dataInst a) v)
      mkForallFVars #[w, v] (fnArrow hTy (← mkAppM ``Exists #[exPred]))

/-- Collect deduplicated `layout_ty` simp lemmas for `ty`. -/
def layoutSimpLemmas (env : Environment) (ty : MTy) :
    TermElabM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  (collectLayoutLemmas env ty).eraseDups.toArray.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)

/-- Prove `goalTy` using tactic `mkTac` with auxiliary proof terms `args` bound in context. -/
def proveWithArgs (goalTy : Expr) (argPrefix : String) (args : Array Expr)
    (mkTac : Array Ident → TermElabM (TSyntax `tactic)) : TermElabM (Option Expr) := do
  let rec go (idx : Nat) (vars : Array Expr) (ids : Array Ident) : TermElabM (Option Expr) := do
    if h : idx < args.size then
      let name := Name.mkSimple s!"{argPrefix}{idx}"
      withLocalDeclD name (← inferType args[idx]) fun v =>
          go (idx + 1) (vars.push v) (ids.push (mkIdent name))
    else
      let tac ← mkTac ids
      let fullGoal ← mkForallFVars vars goalTy
      let fullTac ←
        if ids.isEmpty then
          pure tac
        else
          `(tactic| (intro $ids*; $tac:tactic))
      proveByTacticOpt fullGoal fullTac
  return (← go 0 #[] #[]).map (mkAppN · args)

mutual

/-- Prove `∀ w v, Core.Ty.admits w (Data.ty ty) v = true → ∃ a : ty, Data.toVal a = v` for a
Millipede data type `ty`, using `DataSurj` or unpacking derived structures and enums recursively. -/
partial def proveValAdmitsSurj (ty : MTy) : TermElabM (Option Expr) := do
  let env ← getEnv
  let tyLean ← mtyLeanExpr ty
  let some dataInst ← synthInstance? (mkApp (tc ``Data) tyLean) | return none
  if let some surjInst ← synthInstance? (mkApp2 (tc ``DataSurj) tyLean dataInst) then
    let lam ← withLocalDeclD `__mp_w (tc ``Core.Width) fun w =>
      withLocalDeclD `__mp_v (tc ``Core.Val) fun v => do
        let adm := mkApp3 (tc ``Core.Ty.admits) w (mkApp2 (tc ``Data.ty) tyLean dataInst) v
        withLocalDeclD `__mp_h (← mkEq adm (tc ``Bool.true)) fun h =>
          mkLambdaFVars #[w, v, h] (mkApp6 (tc ``DataSurj.surj) tyLean dataInst surjInst w v h)
    return some lam
  let goalTy ← mkSurjGoalTy tyLean dataInst (mkApp2 (tc ``Data.ty) tyLean dataInst)
  let layouts ← layoutSimpLemmas env ty
  match ty with
  | .struct head fields => proveStructAdmitsSurj head fields goalTy layouts
  | .enum head ctors => proveEnumAdmitsSurj head ctors goalTy layouts
  | _ => return none

/-- Prove surjectivity of `Core.Ty.admits` onto `Data.toVal` for a derived Millipede structure. -/
partial def proveStructAdmitsSurj (head : TyHead) (fields : List (Name × MTy)) (goalTy : Expr)
    (layouts : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TermElabM (Option Expr) := do
  let env ← getEnv
  unless env.contains (head.decl ++ `layout_ty) && env.contains (head.decl ++ `toVal_eq) do
    return none
  let some (.inductInfo indInfo) := env.find? head.decl | return none
  let some ctorName := indInfo.ctors.head? | return none
  let mut fSurjs : Array Expr := #[]
  for (_, fty) in fields do
    let some fsurj ← proveValAdmitsSurj fty | return none
    fSurjs := fSurjs.push fsurj
  proveWithArgs goalTy "__mp_fs" fSurjs fun fsIds => do
    let (layoutId, toValId, ctorId) :=
      (mkCIdent (head.decl ++ `layout_ty), mkCIdent (head.decl ++ `toVal_eq), mkCIdent ctorName)
    let (wId, vId, hId, vsId) :=
      (mkIdent `__mp_w, mkIdent `__mp_v, mkIdent `__mp_h, mkIdent `__mp_vs)
    let mut leafTacs : Array (TSyntax `tactic) := #[← `(tactic|
      simp only [$layoutId:ident, Millipede.Link.ProgramBridge.admits_struct_agg,
        Millipede.Link.ProgramBridge.admitsAll_cons, Millipede.Link.ProgramBridge.admitsAll_nil,
        Bool.and_eq_true, Bool.and_true] at $hId:ident)]
    let mut xIds : Array Ident := #[]
    let mut hxRules : Array (TSyntax `Lean.Parser.Tactic.rwRule) := #[]
    for i in List.range fields.length do
      let (vi, xi, hxi, fsi) :=
        (mkIdent (.mkSimple s!"__mp_v{i}"), mkIdent (.mkSimple s!"__mp_x{i}"),
          mkIdent (.mkSimple s!"__mp_hx{i}"), fsIds[i]!)
      let hiTerm : Term ← if i + 1 == fields.length then `($hId) else `(($hId).1)
      leafTacs := leafTacs.push <| ← `(tactic|
        obtain ⟨$xi:ident, $hxi:ident⟩ := $fsi:ident $wId $vi
          (by (try simp only [$layouts,*]); exact $hiTerm))
      if i + 1 < fields.length then
        leafTacs := leafTacs.push <| ← `(tactic| replace $hId:ident := ($hId:ident).2)
      xIds := xIds.push xi
      hxRules := hxRules.push <| ← `(Lean.Parser.Tactic.rwRule| $hxi:term)
    let mkAppTerm ← if xIds.isEmpty then `($ctorId) else `($ctorId $xIds*)
    let allRules := #[← `(Lean.Parser.Tactic.rwRule| $toValId:ident)] ++ hxRules
    let mut vsTac ← `(tactic|
      cases $vsId:ident with
      | nil =>
        $leafTacs;*
        exact ⟨$mkAppTerm, by rw [$allRules,*]⟩
      | cons _ _ =>
        simp [$layoutId:ident, Millipede.Core.Ty.admits,
          Millipede.Core.TyList.admitsAll] at $hId:ident)
    for iRev in List.range fields.length do
      let vi := mkIdent (.mkSimple s!"__mp_v{fields.length - 1 - iRev}")
      vsTac ← `(tactic|
        cases $vsId:ident with
        | nil =>
          simp [$layoutId:ident, Millipede.Core.Ty.admits,
            Millipede.Core.TyList.admitsAll] at $hId:ident
        | cons $vi:ident $vsId:ident => $vsTac:tactic)
    `(tactic| (
      intro $wId $vId $hId
      cases $vId:ident with
      | agg $vsId:ident => $vsTac:tactic
      | _ => simp [$layoutId:ident, Millipede.Core.Ty.admits] at $hId:ident))

/-- Prove surjectivity of `Core.Ty.admits` onto `Data.toVal` for a derived Millipede enum. -/
partial def proveEnumAdmitsSurj (head : TyHead) (ctors : List (Name × Option MTy)) (goalTy : Expr)
    (layouts : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TermElabM (Option Expr) := do
  let env ← getEnv
  unless env.contains (head.decl ++ `layout_ty) && env.contains (head.decl ++ `instData) do
    return none
  let mut argSurjs : Array Expr := #[]
  let mut slotOf : Std.HashMap Nat Nat := {}
  for ((_, argTy?), idx) in ctors.zipIdx do
    if let some argTy := argTy? then
      let some asurj ← proveValAdmitsSurj argTy | return none
      slotOf := slotOf.insert idx argSurjs.size
      argSurjs := argSurjs.push asurj
  proveWithArgs goalTy "__mp_as" argSurjs fun asIds => do
    let (layoutId, instDataId) :=
      (mkCIdent (head.decl ++ `layout_ty), mkCIdent (head.decl ++ `instData))
    let (wId, vId, hId, tagId, payId, pId, hpId) :=
      (mkIdent `__mp_w, mkIdent `__mp_v, mkIdent `__mp_h, mkIdent `__mp_tag,
        mkIdent `__mp_pay, mkIdent `__mp_p, mkIdent `__mp_hp)
    let mut enumTac ← `(tactic|
      simp [$layoutId:ident, Millipede.Core.Ty.admits,
        Millipede.Core.TyList.admitsAt] at $hId:ident)
    for ((ctorName, argTy?), ctorIdx) in ctors.zipIdx.reverse do
      let ctorId := mkCIdent ctorName
      let branchTac : TSyntax `tactic ← match argTy? with
        | none =>
          `(tactic| (
            cases $payId:ident <;>
              simp [$layoutId:ident, Millipede.Core.Ty.admits,
                Millipede.Core.TyList.admitsAt] at $hId:ident
            exact ⟨$ctorId, by simp [Millipede.Data.toVal, $instDataId:ident]⟩))
        | some _ =>
          let asi := asIds[slotOf[ctorIdx]!]!
          `(tactic| (
            simp only [$layoutId:ident, Millipede.Link.ProgramBridge.admits_enum_val,
              Millipede.Link.ProgramBridge.admitsAt_cons_zero,
              Millipede.Link.ProgramBridge.admitsAt_cons_succ] at $hId:ident
            obtain ⟨$pId:ident, $hpId:ident⟩ := $asi:ident $wId $payId
              (by (try simp only [$layouts,*]); exact $hId:ident)
            exact ⟨$ctorId $pId, by simp [Millipede.Data.toVal, $instDataId:ident, $hpId:ident]⟩))
      enumTac ← `(tactic|
        cases $tagId:ident with
        | zero => $branchTac:tactic
        | succ $tagId:ident => $enumTac:tactic)
    `(tactic| (
      intro $wId $vId $hId
      cases $vId:ident with
      | enum $tagId:ident $payId:ident => $enumTac:tactic
      | _ => simp [$layoutId:ident, Millipede.Core.Ty.admits] at $hId:ident))

end

/-- Prove `∀ w v, Core.Ty.admits w entryRoot v = true → ∃ r : R, Data.toVal r = v` for root
type `root`, aligning `Data.ty R` with `entryRoot` via `layout_ty` when needed. -/
def proveRootSurj (root : MTy) (entryRoot : Expr) : TermElabM (Option Expr) := do
  let env ← getEnv
  let some inner ← proveValAdmitsSurj root | return none
  let tyLean ← mtyLeanExpr root
  let dataInst ← synthInstance (mkApp (tc ``Data) tyLean)
  let layouts ← layoutSimpLemmas env root
  let goalTy ← mkSurjGoalTy tyLean dataInst entryRoot
  proveWithArgs goalTy "__mp_inner" #[inner] fun ids => do
    let fId := ids[0]!
    let (wId, vId, hId) := (mkIdent `__mp_w, mkIdent `__mp_v, mkIdent `__mp_h)
    `(tactic| (
      intro $wId $vId $hId
      exact $fId $wId $vId (by (try simp only [$layouts,*]); exact $hId)))

end Millipede.Meta
