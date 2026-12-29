module

public import Millipede.Meta.Unit
public import Millipede.Link.Program

/-!
# Core/Link program bridge lemmas

Non-meta surjectivity, decode-admission, prefix-disjointness, and reactor-obligation bridge
theorems used by `Millipede.Meta.Program` to connect Lean reactor functions and contracts to
`Link.SourceObligations`.
-/

namespace Millipede.Link.ProgramBridge

open Millipede.Core
open Millipede.Meta

private theorem mapM_range_admits {α : Type} {f : Nat → Option α} {p : α → Bool}
    (hf : ∀ i v, f i = some v → p v = true) :
    ∀ {n : Nat} {xs : List α},
      (List.range n).mapM f = some xs → xs.length == n ∧ xs.all p = true := by
  intro n xs hm
  suffices h :
    ∀ (is : List Nat) (ys : List α), is.mapM f = some ys → ys.length = is.length ∧ ys.all p = true
    by
    have ⟨hlen, hall⟩ := h (List.range n) xs hm
    exact ⟨by simp [hlen], hall⟩
  intro is
  induction is with
  | nil =>
    intro ys h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | cons i rest ih =>
    intro ys h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨y, hy, ys', hrest, rfl⟩
    have ⟨hlen, hall⟩ := ih ys' hrest
    simp [hlen, hall, hf i y hy]

/-- A slot cell decoded from bytes satisfies `Val.isSlotCell` whenever its element decoder produces
admitted values. -/
private theorem slotCell_admits {width : Width} {elem : Ty} {cell : List UInt8} {c : Val}
    (elemOk : ∀ bs v, Ty.decode width elem bs = some v → Ty.admits width elem v = true)
    (hc : Layout.slotCellOfBytes width (Ty.shape width elem) (Ty.decode width elem) cell = some c) :
    Val.isSlotCell (Ty.admits width elem) c = true := by
  change
    (match Layout.bytesToNat (cell.take width.bytes) with
      | 0 => some (.enum 0 .unit)
      | 1 =>
        (Ty.decode width elem
              (cell.drop
                (Layout.payloadOffset width (Layout.slotPayloads (Ty.shape width elem))))).map
          (.enum 1)
      | _ => none) =
      some c at hc
  cases hb : Layout.bytesToNat (cell.take width.bytes) with
  | zero =>
    rw [hb] at hc
    cases hc
    rfl
  | succ b =>
    rw [hb] at hc
    cases b with
    | zero =>
      cases hd :
        Ty.decode width elem
          (cell.drop (Layout.payloadOffset width (Layout.slotPayloads (Ty.shape width elem)))) with
      | none =>
        rw [hd] at hc
        cases hc
      | some e =>
        rw [hd] at hc
        cases hc
        change Ty.admits width elem e = true
        exact elemOk _ e hd
    | succ _ => cases hc

mutual
/-- Any Core value decoded by `Core.Ty.decode` is admitted at that type and word width. -/
public theorem tyDecode_admits (width : Width) :
    ∀ (ty : Ty) (bs : List UInt8) (v : Val),
      Ty.decode width ty bs = some v → Ty.admits width ty v = true
  | .unit, bs, v, h => by
    simp only [Ty.decode, Option.some.injEq] at h
    subst h
    rfl
  | .scalar s, bs, v, h => by
    simp only [Ty.decode] at h
    by_cases hlt : Layout.bytesToNat (List.take (Scalar.bytes width s) bs) < Scalar.size width s
    · rw [ite_eq_left hlt, Option.some.injEq] at h
      subst h
      simp [Ty.admits, hlt]
    · rw [ite_eq_right hlt] at h
      cases h
  | .arr elem len, bs, v, h => by
    simp only [Ty.decode, Option.map_eq_some_iff] at h
    rcases h with ⟨elems, he, rfl⟩
    have ⟨hlen, hall⟩ := mapM_range_admits (fun i e he' => tyDecode_admits width elem _ e he') he
    simp [Ty.admits, hlen, hall]
  | .struct fields linear, bs, v, h => by
    simp only [Ty.decode, Option.map_eq_some_iff] at h
    rcases h with ⟨vs, hv, rfl⟩
    simp [Ty.admits, tyListDecodeFields_admits width fields bs 0 vs hv]
  | .enum payloads linear, bs, v, h => by
    simp only [Ty.decode, Option.map_eq_some_iff] at h
    rcases h with ⟨payload, hp, rfl⟩
    simp [Ty.admits, tyListDecodeAt_admits width payloads _ _ payload hp]
  | .ref _ _, bs, v, h => by simp [Ty.decode] at h
  | .slice _ _, bs, v, h => by simp [Ty.decode] at h
  | .slots elem len, bs, v, h => by
    simp only [Ty.decode, Option.map_eq_some_iff] at h
    rcases h with ⟨cells, hc, rfl⟩
    have ⟨hlen, hall⟩ :=
      mapM_range_admits (fun _ _ hc' => slotCell_admits (tyDecode_admits width elem) hc') hc
    simp [Ty.admits, hlen, hall]
/-- Every field value decoded by `Core.TyList.decodeFields` is admitted by its field type. -/
theorem tyListDecodeFields_admits (width : Width) :
    ∀ (fs : TyList) (bs : List UInt8) (off : Nat) (vs : List Val),
      TyList.decodeFields width fs bs off = some vs → TyList.admitsAll width fs vs = true
  | .nil, bs, off, vs, h => by
    cases h
    rfl
  | .cons t ts, bs, off, vs, h => by
    change
      (match
          Ty.decode width t
            (Layout.window bs (Layout.roundUp off (Ty.align width t)) (Ty.size width t)),
          TyList.decodeFields width ts bs
            (Layout.roundUp off (Ty.align width t) + Ty.size width t) with
        | some v, some vs' => some (v :: vs')
        | _, _ => none) =
        some vs at h
    cases h1 :
        Ty.decode width t
          (Layout.window bs (Layout.roundUp off (Ty.align width t)) (Ty.size width t)) <;>
      rw [h1] at h
    · cases h
    · cases h2 :
          TyList.decodeFields width ts bs
            (Layout.roundUp off (Ty.align width t) + Ty.size width t) <;>
        rw [h2] at h
      · cases h
      · cases h
        change (Ty.admits width t _ && TyList.admitsAll width ts _) = true
        rw [tyDecode_admits width t _ _ h1, tyListDecodeFields_admits width ts bs _ _ h2]
        rfl
/-- A tagged payload decoded by `Core.TyList.decodeAt` is admitted at that variant's type. -/
theorem tyListDecodeAt_admits (width : Width) :
    ∀ (alts : TyList) (tag : Nat) (bs : List UInt8) (v : Val),
      TyList.decodeAt width alts tag bs = some v → TyList.admitsAt width alts tag v = true
  | .nil, tag, bs, v, h => by cases h
  | .cons t ts, 0, bs, v, h => by
    change Ty.decode width t (bs.take (Ty.size width t)) = some v at h
    change Ty.admits width t v = true
    exact tyDecode_admits width t _ v h
  | .cons t ts, tag + 1, bs, v, h => by
    change TyList.decodeAt width ts tag bs = some v at h
    change TyList.admitsAt width ts tag v = true
    exact tyListDecodeAt_admits width ts tag bs v h
end

/-- When no public symbol of `pub` has prefix `pref`, any member `sym` of `pub` fails
`hasCharPrefix pref`. -/
public theorem not_hasCharPrefix_of_mem_all {pub : List String} {pref sym : String}
    (nonePref : (pub.all fun s => !hasCharPrefix pref s) = true) (hmem : pub.contains sym = true) :
    (!hasCharPrefix pref sym) = true := by
  rw [List.all_eq_true] at nonePref
  exact nonePref sym (List.contains_iff_mem.mp hmem)

/-- A string matching prefix `p` fails `hasCharPrefix q` when `p` and `q` differ within their
shared byte length. -/
public theorem not_hasCharPrefix_of_disjoint {p q sym : String}
    (disjoint :
      ((strBytes p).take (min (strBytes p).length (strBytes q).length) !=
          (strBytes q).take (min (strBytes p).length (strBytes q).length)) =
        true)
    (hp : hasCharPrefix p sym = true) : (!hasCharPrefix q sym) = true := by
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hq
  exact hasCharPrefix_disjoint disjoint hp hq

/-- Lift a Lean root invariant `inv : R → Prop` to a Core invariant over `Core.Val`. -/
@[expose]
public def coreInvariant {R : Type} [Data R] (inv : R → Prop) (root : Val) : Prop :=
  ∃ r : R, root = Data.toVal r ∧ inv r

/-- Every initial Core value decoded by `Link.ProgramEntry.rootStart` is admitted by `entry.root`. -/
public theorem rootStart_admits {width : Width} {entry : Link.ProgramEntry} {v : Val}
    (h : Link.ProgramEntry.rootStart width entry = some v) : Ty.admits width entry.root v = true :=
  tyDecode_admits width entry.root _ v h

/-- Establish `Link.SourceObligations.initRequires` from root surjectivity and `initPre`. -/
public theorem initRequires_of {width : Width} {entry : Link.ProgramEntry} {R : Type} [Data R] :
    ∀ {contracts : String → Contract} {initPre : R → Prop},
      (∀ (w : Width) (v : Val), Ty.admits w entry.root v = true → ∃ r : R, Data.toVal r = v) →
        (∀ r : R, initPre r → (contracts entry.init).requires width [Data.toVal r]) →
        (∀ r : R, initPre r) →
        ∀ {root : Val},
          entry.rootStart width = some root →
            Ty.admits width entry.root root = true ∧
              (contracts entry.init).requires width [root] := by
  intro contracts initPre surj hReq hPre root hStart
  have hadm := rootStart_admits hStart
  obtain ⟨r, hr⟩ := surj width root hadm
  refine ⟨hadm, ?_⟩
  rw [← hr]
  exact hReq r (hPre r)

/-- Establish `Link.SourceObligations.stepRequires` from `coreInvariant inv` and `stepPre`. -/
public theorem stepRequires_of {width : Width} {entry : Link.ProgramEntry} {R : Type} [Data R] :
    ∀ {contracts : String → Contract} {inv stepPre : R → Prop},
      (∀ r : R, stepPre r → (contracts entry.step).requires width [Data.toVal r]) →
        (∀ r : R, inv r → stepPre r) →
        ∀ {root : Val}, coreInvariant inv root → (contracts entry.step).requires width [root] := by
  intro contracts inv stepPre hReq hPre root hInv
  rcases hInv with ⟨r, rfl, hr⟩
  exact hReq r (hPre r hr)

/-- Establish `Link.SourceObligations.initEstablishes` for a pure `init` function. -/
public theorem initEstablishes_pure {width : Width} {exits : ExternCall → Bool}
    {entry : Link.ProgramEntry} {R : Type} [Data R] :
    ∀ {contracts : String → Contract} {inv initPre : R → Prop} {initFn : R → Option (Unit × R)},
      (∀ (w : Width) (v : Val), Ty.admits w entry.root v = true → ∃ r : R, Data.toVal r = v) →
        (∀ r : R, initPre r) →
        (∀ r : R, initPre r → ∃ res, initFn r = some res) →
        (∀ {root : Val} {world : World} {res : CallResult},
          (contracts entry.init).ensures width [root] world res →
            ∀ (r : R),
              [root] = [Data.toVal r] →
                ∀ p,
                  initFn r = some p →
                    res =
                      { result := Data.toVal p.fst, finals := [Data.toVal p.snd],
                        world := world }) →
        (∀ r p, initFn r = some p → inv p.2) →
        ∀ {root root' : Val} {world : World} {r : CallResult},
          entry.rootStart width = some root →
            (contracts entry.init).ensures width [root] world r →
            r.finals = [root'] →
            (Link.Reactor.cutAtExit exits (r.world.drop world.length)).2 = false →
            coreInvariant inv root' := by
  intro contracts inv initPre initFn surj hPre hSpec hEns hEst root root' world r hStart hens hfin _
  obtain ⟨r0, hr0⟩ := surj width root (rootStart_admits hStart)
  obtain ⟨p, hp⟩ := hSpec r0 (hPre r0)
  have hr := hEns hens r0 (by rw [hr0]) p hp
  subst hr
  simp only [List.cons.injEq, and_true] at hfin
  exact ⟨p.2, hfin.symm, hEst r0 p hp⟩

/-- Establish `Link.SourceObligations.stepPreserves` for a pure `step` function. -/
public theorem stepPreserves_pure {width : Width} {exits : ExternCall → Bool}
    {entry : Link.ProgramEntry} {R : Type} [Data R] :
    ∀ {contracts : String → Contract} {inv stepPre : R → Prop} {stepFn : R → Option (Unit × R)},
      (∀ r : R, inv r → stepPre r) →
        (∀ r : R, stepPre r → ∃ res, stepFn r = some res) →
        (∀ {root : Val} {world : World} {res : CallResult},
          (contracts entry.step).ensures width [root] world res →
            ∀ (r : R),
              [root] = [Data.toVal r] →
                ∀ p,
                  stepFn r = some p →
                    res =
                      { result := Data.toVal p.fst, finals := [Data.toVal p.snd],
                        world := world }) →
        (∀ r p, inv r → stepFn r = some p → inv p.2) →
        ∀ {root root' : Val} {world : World} {r : CallResult},
          coreInvariant inv root →
            (contracts entry.step).ensures width [root] world r →
            r.finals = [root'] →
            (Link.Reactor.cutAtExit exits (r.world.drop world.length)).2 = false →
            coreInvariant inv root' := by
  intro contracts inv stepPre stepFn hPre hSpec hEns hStep root root' world r hInv hens hfin _
  rcases hInv with ⟨r0, rfl, hr0⟩
  obtain ⟨p, hp⟩ := hSpec r0 (hPre r0 hr0)
  have hr := hEns hens r0 rfl p hp
  subst hr
  simp only [List.cons.injEq, and_true] at hfin
  exact ⟨p.2, hfin.symm, hStep r0 p hr0 hp⟩

/-- Establish `Link.SourceObligations.initEstablishes` for an effectful `init` function. -/
-- readability-allow: binders (fixed mkAppN ABI consumed by Millipede/Meta/ProgramObligations.lean)
public theorem initEstablishes_effect {width : Width} {exits : ExternCall → Bool}
    {entry : Link.ProgramEntry} {R : Type} [Data R] {contracts : String → Contract}
    {inv initPre : R → Prop} {initPost : R → Unit → R → World → List Event → Width → Prop}
    (surj : ∀ (w : Width) (v : Val), Ty.admits w entry.root v = true → ∃ r : R, Data.toVal r = v)
    (hPre : ∀ r : R, initPre r)
    (hEns :
      ∀ {root : Val} {world : World} {res : CallResult},
        (contracts entry.init).ensures width [root] world res →
          ∀ (r : R),
            [root] = [Data.toVal r] →
              initPre r →
              ∃ (b : Unit × R) (events : List Event),
                (Data.toVal b.fst, [Data.toVal b.snd]) = (res.result, res.finals) ∧
                  res.world = world ++ events ∧ initPost r b.fst b.snd world events width)
    (hEst :
      ∀ r r' world events,
        initPre r →
          initPost r () r' world events width →
          (Link.Reactor.cutAtExit exits events).snd = false → inv r')
    {root root' : Val} {world : World} {r : CallResult} (hStart : entry.rootStart width = some root)
    (hens : (contracts entry.init).ensures width [root] world r) (hfin : r.finals = [root'])
    (hcont : (Link.Reactor.cutAtExit exits (r.world.drop world.length)).2 = false) :
    coreInvariant inv root' := by
  obtain ⟨r0, hr0⟩ := surj width root (rootStart_admits hStart)
  obtain ⟨b, events, rest⟩ := hEns hens r0 (by rw [hr0]) (hPre r0)
  obtain ⟨henc, hworld, hpost⟩ := rest
  have hfin' : [Data.toVal b.snd] = [root'] := (Prod.mk.inj henc).2.trans hfin
  simp only [List.cons.injEq, and_true] at hfin'
  have hcont' : (Link.Reactor.cutAtExit exits events).snd = false := by simpa [hworld] using hcont
  rcases b with ⟨⟨⟩, r1⟩
  exact ⟨r1, hfin'.symm, hEst r0 r1 world events (hPre r0) hpost hcont'⟩

/-- Establish `Link.SourceObligations.stepPreserves` for an effectful `step` function. -/
-- readability-allow: binders (fixed mkAppN ABI consumed by Millipede/Meta/ProgramObligations.lean)
public theorem stepPreserves_effect {width : Width} {exits : ExternCall → Bool}
    {entry : Link.ProgramEntry} {R : Type} [Data R] {contracts : String → Contract}
    {inv stepPre : R → Prop} {stepPost : R → Unit → R → World → List Event → Width → Prop}
    (hPre : ∀ r : R, inv r → stepPre r)
    (hEns :
      ∀ {root : Val} {world : World} {res : CallResult},
        (contracts entry.step).ensures width [root] world res →
          ∀ (r : R),
            [root] = [Data.toVal r] →
              stepPre r →
              ∃ (b : Unit × R) (events : List Event),
                (Data.toVal b.fst, [Data.toVal b.snd]) = (res.result, res.finals) ∧
                  res.world = world ++ events ∧ stepPost r b.fst b.snd world events width)
    (hStep :
      ∀ r r' world events,
        inv r →
          stepPost r () r' world events width →
          (Link.Reactor.cutAtExit exits events).snd = false → inv r')
    {root root' : Val} {world : World} {r : CallResult} (hInv : coreInvariant inv root)
    (hens : (contracts entry.step).ensures width [root] world r) (hfin : r.finals = [root'])
    (hcont : (Link.Reactor.cutAtExit exits (r.world.drop world.length)).2 = false) :
    coreInvariant inv root' := by
  rcases hInv with ⟨r0, rfl, hr0⟩
  obtain ⟨b, events, rest⟩ := hEns hens r0 rfl (hPre r0 hr0)
  obtain ⟨henc, hworld, hpost⟩ := rest
  have hfin' : [Data.toVal b.snd] = [root'] := (Prod.mk.inj henc).2.trans hfin
  simp only [List.cons.injEq, and_true] at hfin'
  have hcont' : (Link.Reactor.cutAtExit exits events).snd = false := by simpa [hworld] using hcont
  rcases b with ⟨⟨⟩, r1⟩
  exact ⟨r1, hfin'.symm, hStep r0 r1 world events hr0 hpost hcont'⟩

/-- Unfold `Core.Ty.admits` on a struct value `Core.Val.agg`. -/
public theorem admits_struct_agg {width : Width} {fields : TyList} {linear : Bool} {vs : List Val} :
    Ty.admits width (.struct fields linear) (.agg vs) = TyList.admitsAll width fields vs := by rfl

/-- Unfold `Core.TyList.admitsAll` at `nil` and `[]`. -/
public theorem admitsAll_nil {width : Width} : TyList.admitsAll width .nil [] = true := by rfl

/-- Unfold `Core.TyList.admitsAll` at `cons` and `::`. -/
public theorem admitsAll_cons {width : Width} {t : Ty} {ts : TyList} {v : Val} {vs : List Val} :
    TyList.admitsAll width (.cons t ts) (v :: vs) =
      (Ty.admits width t v && TyList.admitsAll width ts vs) := by
  rfl

/-- Unfold `Core.Ty.admits` on an enum value `Core.Val.enum`. -/
public theorem admits_enum_val {width : Width} {payloads : TyList} {linear : Bool} {tag : Nat}
    {payload : Val} :
    Ty.admits width (.enum payloads linear) (.enum tag payload) =
      TyList.admitsAt width payloads tag payload := by
  rfl

/-- Unfold `Core.TyList.admitsAt` at tag `0`. -/
public theorem admitsAt_cons_zero {width : Width} {t : Ty} {ts : TyList} {v : Val} :
    TyList.admitsAt width (.cons t ts) 0 v = Ty.admits width t v := by rfl

/-- Unfold `Core.TyList.admitsAt` at tag `k + 1`. -/
public theorem admitsAt_cons_succ {width : Width} {t : Ty} {ts : TyList} {k : Nat} {v : Val} :
    TyList.admitsAt width (.cons t ts) (k + 1) v = TyList.admitsAt width ts k v := by rfl

open Std.WP in
/-- Extract the result existence witness from a `Triple` specification and precondition. -/
public theorem spec_is_some {α : Type} {x : Option α} {P : Prop} {Q : α → Prop}
    (h : Std.WP.Triple x P Q Lean.Order.bot) (hp : P) : ∃ res, x = some res :=
  let ⟨res, hres, _⟩ := Millipede.Triple.option_some h hp
  ⟨res, hres⟩

end Millipede.Link.ProgramBridge
