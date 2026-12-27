module

public import Millipede.Meta.Unit
public import Millipede.Link.Program
public meta import Millipede.Meta.Unit
public meta import Millipede.Link.Program

/-!
# Externs and programs

`mp extern c "sym" f (params) stack S cost N : T` declares a C function and
`mp extern syscall n f (params) : T` a Linux system call. A call of an extern is an event of the
world, answered by the oracle, so a function that calls an extern, directly or through a callee,
has no normal form, and its obligations are proved on its Core term, by the interval analysis or
with `mp prove`.

The `stack` and `cost` clauses of a C function are numbers known before the program runs: the
stack bytes the function uses besides its return address, and the instructions of one call.
Both are trusted, and a caller's declared cost and stack include them. A caller of a C function
that declares only one of them, or neither, has no bound, because the declaration of that C
function does not bound a call. The compile reads the declaration of each C function a module
calls as it reads the declaration of an import, from `Driver.cDecl`, and the ledger lists it. Two
declarations of one C symbol state the same bounds.

`mp program p units [A, B] (root : R) init f step g invariant I` declares a reactor: the root of
type `R`, which `f` sets up once and `g` updates again and again, each with the signature
`(&mut R) → Unit`. Its code is the compiled units of the modules `A` and `B`, and of the current
module when it ends with `mp unit`, in that order. It defines `p : Link.ProgramEntry`, the
program's name, root and entry symbols, and `mp build p "path"` links the units with
`Link.linkUnits` for x86-64 Linux, or for the target that `target "aarch64-linux"` names, and writes
the executable. Each module's unit for that target is the one `mp unit` compiled when
`set_option mp.targets` listed it; a module without one is refused, so no unit is linked with
another target's. Before the link,
`Driver.withInstances` compiles each instance of a generic function that the units call, once, in
the unit that defines the function, and `mp build` writes each instance's object beside the
executable. A program is declared in a module,
which imports the listed modules as any caller does. The link reads each unit's object, which a
module publishes only to a file that sees its private part, so `mp build` runs in a separate file
that only links: a file that is not a module, which imports the program's module, and which
defines and proves nothing.

An extern may state a contract over its parameters and its `result`, `ensures Q`, which defines
`f.Post` and `f.Assumption`, the assumption that every event of `f` answers as `Q` says. The oracle
may answer anything, so the contract is trusted: the extern's triple gives `Q` of a result whose
event meets the assumption, and a program's `p.Assumed` is the conjunction of the assumptions of
the externs its module sees. The ledger that `mp build` writes beside the executable, at
`path.ledger`, lists each contract with its statement.

The clause `trace T` of `mp program` states a trace invariant `T : R → List Event → Prop` over the
root and the trace so far. It defines `p.TraceObligations`, that `init` establishes `T` from the
empty trace and `step` preserves it, each by its contract and under `p.Assumed`, which the program
proves as an ordinary theorem. `Link.Headline.Holds.prefixTraces_of_invariant` then carries a
property that `T` gives, closed under prefixes, to the machine's traces. Both `init` and `step`
must be effectful, since a pure function has no trace contract.
-/

namespace Millipede.Meta

open Millipede.Core

private theorem mapM_range_admits {α : Type} {f : Nat → Option α} {xs : List α} {p : α → Bool}
    {n : Nat} (hf : ∀ i v, f i = some v → p v = true) (hm : (List.range n).mapM f = some xs) :
    xs.length == n ∧ xs.all p = true := by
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
    subst h; simp
  | cons i rest ih =>
    intro ys h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨y, hy, ys', hrest, rfl⟩
    have ⟨hlen, hall⟩ := ih ys' hrest
    simp [hlen, hall, hf i y hy]

mutual
/-- Any Core value decoded by `Core.Ty.decode` is admitted at that type and word width. -/
public theorem tyDecode_admits (width : Width) :
    ∀ (ty : Ty) (bs : List UInt8) (v : Val),
      Ty.decode width ty bs = some v → Ty.admits width ty v = true
  | .unit, bs, v, h => by
    simp only [Ty.decode, Option.some.injEq] at h
    subst h; rfl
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
    have hcell :
      ∀ i c,
        Layout.slotCellOfBytes width (Ty.shape width elem) (Ty.decode width elem)
              (Layout.window bs
                (i * (Layout.enumShape width (Layout.slotPayloads (Ty.shape width elem))).size)
                (Layout.enumShape width (Layout.slotPayloads (Ty.shape width elem))).size) =
            some c →
          Val.isSlotCell (Ty.admits width elem) c = true := by
      intro i c hc'
      let cell :=
        Layout.window bs
          (i * (Layout.enumShape width (Layout.slotPayloads (Ty.shape width elem))).size)
          (Layout.enumShape width (Layout.slotPayloads (Ty.shape width elem))).size
      change
        (match Layout.bytesToNat (cell.take width.bytes) with
          | 0 => some (.enum 0 .unit)
          | 1 =>
            (Ty.decode width elem
                  (cell.drop
                    (Layout.payloadOffset width (Layout.slotPayloads (Ty.shape width elem))))).map
              (.enum 1)
          | _ => none) =
          some c at hc'
      cases hb : Layout.bytesToNat (cell.take width.bytes) with
      | zero =>
        rw [hb] at hc'; cases hc'; rfl
      | succ b =>
        rw [hb] at hc'
        cases b with
        | zero =>
          cases hd :
            Ty.decode width elem
              (cell.drop
                (Layout.payloadOffset width (Layout.slotPayloads (Ty.shape width elem)))) with
          | none =>
            rw [hd] at hc'; cases hc'
          | some e =>
            rw [hd] at hc'
            cases hc'
            change Ty.admits width elem e = true
            exact tyDecode_admits width elem _ e hd
        | succ _ => cases hc'
    have ⟨hlen, hall⟩ := mapM_range_admits hcell hc
    simp [Ty.admits, hlen, hall]
/-- Every field value decoded by `Core.TyList.decodeFields` is admitted by its field type. -/
theorem tyListDecodeFields_admits (width : Width) :
    ∀ (fs : TyList) (bs : List UInt8) (off : Nat) (vs : List Val),
      TyList.decodeFields width fs bs off = some vs → TyList.admitsAll width fs vs = true
  | .nil, bs, off, vs, h => by
    cases h; rfl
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

/-- Typeclass witnessing that every Core value admitted at `Data.ty α` comes from some Lean value
of type `α` via `Data.toVal`. This is a proof obligation. -/
public class DataSurj (α : Type) [Data α] : Prop where
  /-- witness a Lean value `a : α` whose encoding equals an admitted Core value `v` -/
  surj :
    ∀ {width : Width} {v : Val}, Ty.admits width (Data.ty α) v = true → ∃ a : α, Data.toVal a = v

public instance : DataSurj Unit where
  surj {width v} h := by
    cases v <;> simp [Data.ty, Ty.admits] at h
    exact ⟨(), Data.toVal_unit ()⟩

public instance : DataSurj Bool where
  surj {width v} h := by
    cases v with
    | scalar s
      n =>
      simp only [Data.ty, Ty.bool, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hlt⟩
      simp only [Scalar.size] at hlt
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    | _ => simp [Data.ty, Ty.bool, Ty.admits] at h

public instance : DataSurj UInt8 where
  surj {width v} h := by
    cases v with
    | scalar s
      n =>
      simp only [Data.ty, Ty.u8, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hlt⟩
      simp only [Scalar.size] at hlt
      exact ⟨UInt8.ofNat n, by simp [Data.toVal, Val.u8, Nat.mod_eq_of_lt hlt]⟩
    | _ => simp [Data.ty, Ty.u8, Ty.admits] at h

public instance : DataSurj UInt32 where
  surj {width v} h := by
    cases v with
    | scalar s
      n =>
      simp only [Data.ty, Ty.u32, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hlt⟩
      simp only [Scalar.size] at hlt
      exact ⟨UInt32.ofNat n, by simp [Data.toVal, Nat.mod_eq_of_lt hlt]⟩
    | _ => simp [Data.ty, Ty.u32, Ty.admits] at h

public instance : DataSurj UInt64 where
  surj {width v} h := by
    cases v with
    | scalar s
      n =>
      simp only [Data.ty, Ty.u64, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hlt⟩
      simp only [Scalar.size] at hlt
      exact ⟨UInt64.ofNat n, by simp [Data.toVal, Val.u64, Nat.mod_eq_of_lt hlt]⟩
    | _ => simp [Data.ty, Ty.u64, Ty.admits] at h

public instance : DataSurj Int32 where
  surj {width v} h := by
    cases v with
    | scalar s
      n =>
      simp only [Data.ty, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hlt⟩
      simp only [Scalar.size] at hlt
      exact ⟨Int32.ofBitVec (BitVec.ofNat 32 n), by simp [Data.toVal, Nat.mod_eq_of_lt hlt]⟩
    | _ => simp [Data.ty, Ty.admits] at h

public instance : DataSurj Int64 where
  surj {width v} h := by
    cases v with
    | scalar s
      n =>
      simp only [Data.ty, Ty.i64, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hlt⟩
      simp only [Scalar.size] at hlt
      exact
        ⟨Int64.ofBitVec (BitVec.ofNat 64 n), by simp [Data.toVal, Val.i64, Nat.mod_eq_of_lt hlt]⟩
    | _ => simp [Data.ty, Ty.i64, Ty.admits] at h

public instance : DataSurj usize where
  surj {width v} h := by
    cases v with
    | scalar s
      n =>
      simp only [Data.ty, Ty.usize, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, _⟩
      exact ⟨n, rfl⟩
    | _ => simp [Data.ty, Ty.usize, Ty.admits] at h

public instance {α β : Type} [Data α] [Data β] [DataSurj α] [DataSurj β] : DataSurj (α × β) where
  surj {width v} h := by
    cases v with
    | agg vs =>
      simp only [Data.ty, Ty.admits] at h
      rcases vs with _ | ⟨a, _ | ⟨b, _ | rest⟩⟩
      · change false = true at h; cases h
      · change (Ty.admits width (Data.ty α) a && false) = true at h
        rw [Bool.and_false] at h; cases h
      · change
          (Ty.admits width (Data.ty α) a && (Ty.admits width (Data.ty β) b && true)) = true at h
        rw [Bool.and_eq_true, Bool.and_true] at h
        obtain ⟨xa, ha⟩ := DataSurj.surj h.1
        obtain ⟨xb, hb⟩ := DataSurj.surj h.2
        exact ⟨(xa, xb), by simp [Data.toVal, ha, hb]⟩
      · change
          (Ty.admits width (Data.ty α) a && (Ty.admits width (Data.ty β) b && false)) = true at h
        simp only [Bool.and_false] at h; cases h
    | _ => simp [Data.ty, Ty.admits] at h

/-- Surjectivity of `Vector.toList.map Data.toVal` over admitted Core element lists. -/
theorem vec_surj {α : Type} [Data α] [DataSurj α] {width : Width} :
    ∀ {n : Nat} {vs : List Val},
      vs.length = n →
        vs.all (Ty.admits width (Data.ty α)) = true →
        ∃ xs : Vector α n, xs.toList.map Data.toVal = vs
  | 0, [], _, _ => ⟨#v[], rfl⟩
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, [], hlen, _ => by simp at hlen
  | n + 1, v :: vs, hlen, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨x, hx⟩ := DataSurj.surj hall.1
    obtain ⟨xs, hxs⟩ :=
      vec_surj (n := n)
        (by
          simp at hlen; omega)
        hall.2
    refine
      ⟨⟨#[x] ++ xs.toArray, by
          simp; omega⟩,
        ?_⟩
    have hlist :
      (⟨#[x] ++ xs.toArray, by
              simp; omega⟩ :
            Vector α (n + 1)).toList =
        x :: xs.toList := by
      simp [Vector.toList]
    rw [hlist, List.map_cons, hx, hxs]

public instance {α : Type} {n : Nat} [Data α] [DataSurj α] : DataSurj (Arr α n) where
  surj {width v} h := by
    cases v with
    | agg vs =>
      simp only [Data.ty, Ty.admits, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨xs, hxs⟩ := vec_surj (α := α) h.1 h.2
      exact ⟨xs, by rw [Data.toVal_arr, hxs]⟩
    | _ => simp [Data.ty, Ty.admits] at h

public instance {ε α : Type} [Data ε] [Data α] [DataSurj ε] [DataSurj α] : DataSurj (Result ε α) where
  surj {width v} h := by
    cases v with
    | enum tag payload =>
      rcases tag with _ | _ | tag
      · change Ty.admits width (Data.ty α) payload = true at h
        obtain ⟨a, ha⟩ := DataSurj.surj h
        exact ⟨Result.ok a, by simp [Data.toVal, Val.ok, ha]⟩
      · change Ty.admits width (Data.ty ε) payload = true at h
        obtain ⟨e, he⟩ := DataSurj.surj h
        exact ⟨Result.err e, by simp [Data.toVal, Val.err, he]⟩
      · change false = true at h; cases h
    | _ => simp [Data.ty, Ty.result, Ty.admits] at h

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
@[expose] public def coreInvariant {R : Type} [Data R] (inv : R → Prop) (root : Val) : Prop :=
  ∃ r : R, root = Data.toVal r ∧ inv r

/-- Every initial Core value decoded by `Link.ProgramEntry.rootStart` is admitted by `entry.root`. -/
public theorem rootStart_admits {width : Width} {entry : Link.ProgramEntry} {v : Val}
    (h : Link.ProgramEntry.rootStart width entry = some v) : Ty.admits width entry.root v = true :=
  tyDecode_admits width entry.root _ v h

/-- Establish `Link.SourceObligations.initRequires` from root surjectivity and `initPre`. -/
public theorem initRequires_of {width : Width} {entry : Link.ProgramEntry} {R : Type} [Data R]
    {contracts : String → Contract} {initPre : R → Prop}
    (surj : ∀ (w : Width) (v : Val), Ty.admits w entry.root v = true → ∃ r : R, Data.toVal r = v)
    (hReq : ∀ r : R, initPre r → (contracts entry.init).requires width [Data.toVal r])
    (hPre : ∀ r : R, initPre r) {root : Val} (hStart : entry.rootStart width = some root) :
    Ty.admits width entry.root root = true ∧ (contracts entry.init).requires width [root] := by
  have hadm := rootStart_admits hStart
  obtain ⟨r, hr⟩ := surj width root hadm
  exact ⟨hadm, hr ▸ hReq r (hPre r)⟩

/-- Establish `Link.SourceObligations.stepRequires` from `coreInvariant inv` and `stepPre`. -/
public theorem stepRequires_of {width : Width} {entry : Link.ProgramEntry} {R : Type} [Data R]
    {contracts : String → Contract} {inv stepPre : R → Prop}
    (hReq : ∀ r : R, stepPre r → (contracts entry.step).requires width [Data.toVal r])
    (hPre : ∀ r : R, inv r → stepPre r) {root : Val} (hInv : coreInvariant inv root) :
    (contracts entry.step).requires width [root] := by
  rcases hInv with ⟨r, rfl, hr⟩
  exact hReq r (hPre r hr)

/-- Establish `Link.SourceObligations.initEstablishes` for a pure `init` function. -/
public theorem initEstablishes_pure {width : Width} {exits : ExternCall → Bool} {entry : Link.ProgramEntry}
    {R : Type} [Data R] {contracts : String → Contract} {inv initPre : R → Prop}
    {initFn : R → Option (Unit × R)}
    (surj : ∀ (w : Width) (v : Val), Ty.admits w entry.root v = true → ∃ r : R, Data.toVal r = v)
    (hPre : ∀ r : R, initPre r) (hSpec : ∀ r : R, initPre r → ∃ res, initFn r = some res)
    (hEns :
      ∀ {root : Val} {world : World} {res : CallResult},
        (contracts entry.init).ensures width [root] world res →
          ∀ (r : R),
            [root] = [Data.toVal r] →
              ∀ p,
                initFn r = some p →
                  res =
                    { result := Data.toVal p.fst, finals := [Data.toVal p.snd], world := world })
    (hEst : ∀ r p, initFn r = some p → inv p.2) {root root' : Val} {world : World} {r : CallResult}
    (hStart : entry.rootStart width = some root)
    (hens : (contracts entry.init).ensures width [root] world r) (hfin : r.finals = [root'])
    (_ : (Link.Reactor.cutAtExit exits (r.world.drop world.length)).2 = false) :
    coreInvariant inv root' := by
  obtain ⟨r0, hr0⟩ := surj width root (rootStart_admits hStart)
  obtain ⟨p, hp⟩ := hSpec r0 (hPre r0)
  have hr := hEns hens r0 (by rw [hr0]) p hp
  subst hr
  simp only [List.cons.injEq, and_true] at hfin
  exact ⟨p.2, hfin.symm, hEst r0 p hp⟩

/-- Establish `Link.SourceObligations.stepPreserves` for a pure `step` function. -/
public theorem stepPreserves_pure {width : Width} {exits : ExternCall → Bool} {entry : Link.ProgramEntry}
    {R : Type} [Data R] {contracts : String → Contract} {inv stepPre : R → Prop}
    {stepFn : R → Option (Unit × R)} (hPre : ∀ r : R, inv r → stepPre r)
    (hSpec : ∀ r : R, stepPre r → ∃ res, stepFn r = some res)
    (hEns :
      ∀ {root : Val} {world : World} {res : CallResult},
        (contracts entry.step).ensures width [root] world res →
          ∀ (r : R),
            [root] = [Data.toVal r] →
              ∀ p,
                stepFn r = some p →
                  res =
                    { result := Data.toVal p.fst, finals := [Data.toVal p.snd], world := world })
    (hStep : ∀ r p, inv r → stepFn r = some p → inv p.2) {root root' : Val} {world : World}
    {r : CallResult} (hInv : coreInvariant inv root)
    (hens : (contracts entry.step).ensures width [root] world r) (hfin : r.finals = [root'])
    (_ : (Link.Reactor.cutAtExit exits (r.world.drop world.length)).2 = false) :
    coreInvariant inv root' := by
  rcases hInv with ⟨r0, rfl, hr0⟩
  obtain ⟨p, hp⟩ := hSpec r0 (hPre r0 hr0)
  have hr := hEns hens r0 rfl p hp
  subst hr
  simp only [List.cons.injEq, and_true] at hfin
  exact ⟨p.2, hfin.symm, hStep r0 p hr0 hp⟩

/-- Establish `Link.SourceObligations.initEstablishes` for an effectful `init` function. -/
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
  obtain ⟨b, events, henc, hworld, hpost⟩ := hEns hens r0 (by rw [hr0]) (hPre r0)
  have hfin' : [Data.toVal b.snd] = [root'] := (Prod.mk.inj henc).2.trans hfin
  simp only [List.cons.injEq, and_true] at hfin'
  have hcont' : (Link.Reactor.cutAtExit exits events).snd = false := by simpa [hworld] using hcont
  rcases b with ⟨⟨⟩, r1⟩
  exact ⟨r1, hfin'.symm, hEst r0 r1 world events (hPre r0) hpost hcont'⟩

/-- Establish `Link.SourceObligations.stepPreserves` for an effectful `step` function. -/
public theorem stepPreserves_effect {width : Width} {exits : ExternCall → Bool} {entry : Link.ProgramEntry}
    {R : Type} [Data R] {contracts : String → Contract} {inv stepPre : R → Prop}
    {stepPost : R → Unit → R → World → List Event → Width → Prop}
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
  obtain ⟨b, events, henc, hworld, hpost⟩ := hEns hens r0 rfl (hPre r0 hr0)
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

end Millipede.Meta

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-- The `stack` clause of a C function: the stack bytes it uses besides its return address. -/
syntax mpStack := &" stack " term

/-- `mp extern c "sym" f (params) effects [c] stack S cost N ensures Q : T` declares the C function
`sym` as `f`, of the classes `c`, which uses at most `S` bytes of stack besides its return address,
runs at most `N` instructions in one call, and gives back a result that meets the contract `Q`. -/
syntax (name := mpExternC) "mp " "extern " &"c " str ident (ppSpace bracketedBinder)* (mpEffects)?
  (mpStack)? (mpCost)? (mpEnsures)? " : " term : command

/-- `mp extern syscall n f (params) effects [c] ensures Q : T` declares the Linux system call
number `n` as `f`, of the classes `c`, which gives back a result that meets the contract `Q`. -/
syntax (name := mpExternSyscall) "mp " "extern " &"syscall " num ident (ppSpace bracketedBinder)*
  (mpEffects)? (mpEnsures)? " : " term : command

/-- The term of an optional `ensures` clause. -/
def ensuresOf (clause? : Option (TSyntax ``mpEnsures)) : Option Term :=
  clause?.bind fun
    | `(mpEnsures| ensures $q) => some q
    | _ => none

/-- The name of an extern's events, as a term. -/
def externNameTerm : Callee → CommandElabM Term
  | .externC sym => `(Millipede.ExternName.cfn $(quote sym))
  | .syscall n => `(Millipede.ExternName.syscall $(quote n))
  | .fn _ => throwError "a Millipede function is not an extern"

/-- Define the contract `contract` of the extern `decl`: `f.Post` over its parameters and its
`result`, each word or byte read as its number, and `f.Assumption`, the assumption about the world
that every event of the extern answers as `f.Post` says (`Effect.Answers`), which the ledger lists.
The result is a word, a byte or `Unit`, so that it reads the same at every width. -/
def defineExternContract (decl : FnDecl) (contract : Term) : CommandElabM Unit := do
  unless decl.result matches .scalar .u64 | .scalar .u8 | .unit do
    throwErrorAt contract "the result of an extern with a contract is a word, a byte or `Unit`"
  let name := decl.name
  liftTermElabM do
      let post ← elabContract (decl.params ++ [(`result, decl.result)]) (some contract)
      addMpDef (name ++ `Post) (← inferType post) post (expose := true)
  let ys := (Array.range decl.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
  let binders ←
    (ys.zip decl.params.toArray).mapM fun (y, (_, ty)) => do
        `(bracketedBinder| ($y : $(← liftTermElabM ty.lean)))
  let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
  let resultTy ← liftTermElabM decl.result.lean
  let value ←
    `(Millipede.Effect.Answers $(← externNameTerm decl.callee) $(mkCIdent (name ++ `sig))
          (fun (__mp_v : $resultTy) => Millipede.Data.toVal __mp_v)
          (fun (__mp_passed : List Millipede.Core.Val) (__mp_b : $resultTy) =>
            ∀ $binders *,__mp_passed= [ $vals,*] → $(mkCIdent (name ++ `Post)) $ys* __mp_b))
  let ty ← `(Millipede.Event → Prop)
  elabGenerated
      (←
        `(
public def $(rootIdent (name ++ `Assumption)) : $ty :=
$value))
      [name ++ `Assumption]
  checkGenerated (name ++ `Assumption) #[] value ty

/-- The contracts of the externs that a program whose functions have the effect classes `reached`
may call: each extern of the imported declarations that states one and has a class that a class
in `reached` covers, with the assumption about the world it makes. The classes come from the
declarations of `init` and `step`, so an imported extern that no code of the program can reach adds
no assumption, and a step of class `stdio` reaches an extern of class `stdio.in`. -/
def externContracts (env : Environment) (reached : List Name) : List FnDecl :=
  (declExt.getState env).toList.filterMap fun (n, info) =>
    if
        info.extern?.isSome && env.contains (n ++ `Assumption) &&
          info.effects.any (fun c => reached.any (·.isPrefixOf c)) then
      some info
    else none

/-- The ledger's entry of an extern's contract: the extern and the statement of `f.Post`. -/
def ledgerContract (info : FnDecl) : CommandElabM Ledger.ExternContract := do
  let what :=
    match info.extern? with
    | some (.syscall n) => s!"system call {n}"
    | _ => info.sym
  let some (.defnInfo post) := (← getEnv).find? (info.name ++ `Post)
    | throwError "the contract `{info.name ++ `Post}` is not visible"
  let statement ←
    liftTermElabM do
        return toString (← ppExpr post.value)
  return { callee := s!"{what} ({info.name})", statement }

/-- Register the extern that `stx` declares. An extern that declares no classes has the class of
its own name, and a caller needs no capability for it. -/
@[command_elab mpExternC, command_elab mpExternSyscall]
def elabMpExtern : CommandElab := fun stx => do
  let (callee, id, binders, eff, resultStx, stack?, cost?, ensures?) ← match stx with
    | `(mp extern c $sym:str $id:ident $binders* $[$eff:mpEffects]? $[$stk:mpStack]?
        $[$bound:mpCost]? $[$ens:mpEnsures]? : $ty) =>
      let stack? ← stk.mapM fun
        | `(mpStack| stack $n) => pure n
        | _ => throwUnsupportedSyntax
      let cost? ← bound.mapM fun
        | `(mpCost| cost $n) => pure n
        | _ => throwUnsupportedSyntax
      pure (Callee.externC sym.getString, id, binders, eff, ty, stack?, cost?, ensuresOf ens)
    | `(mp extern syscall $n:num $id:ident $binders* $[$eff:mpEffects]? $[$ens:mpEnsures]? :
        $ty) =>
      pure (Callee.syscall n.getNat, id, binders, eff, ty, none, none, ensuresOf ens)
    | _ => throwUnsupportedSyntax
  requireModule stx "mp extern"
  liftCoreM (refuseTacticBlocks stx "mp extern")
  let name := (← getCurrNamespace) ++ id.getId
  refuseTakenNames name
  let declared? := declaredEffects eff
  if declared? == some [] then throwErrorAt id "an extern has at least one class"
  let (params, result) ← liftTermElabM <| withSealedBodies do
    let go : CheckM (List (Name × MTy) × MTy) := do
      let params ← readParams (binders.map (·.raw))
      for (x, ty) in params do
        unless ty matches .scalar _ | .slice _ (.scalar .u8) do
          throwErrorAt id "the parameter `{x}` of an extern is a scalar or a byte slice"
      return (params, ← checkType resultStx)
    go.run' 0
  let labels ← liftTermElabM <| withSealedBodies <| (externLabels (binders.map (·.raw)) resultStx).run' 0
  let sig : Sig := { params := params.map (·.2.core), result := result.core }
  let sym := match callee with
    | .externC s => s
    | _ => toString name
  let declaredCost? ← cost?.mapM (elabStaticNat · "a cost bound")
  let declaredStack? ← stack?.mapM (elabStaticNat · "a stack bound")
  -- a C function's bounds are the module's trust in it, so one symbol has one pair of them
  if let .externC csym := callee then
    if let some old := findCSym? (← getEnv) csym then
      if old.declaredCost? != declaredCost? || old.declaredStack? != declaredStack? then
        throwErrorAt id "the C function `{csym}` is already declared with other bounds; a symbol \
          has one declaration"
  -- `f.sig` marks this module as the extern's, so that an importer keeps its record
  liftTermElabM (addMpDef (name ++ `sig) (mkConst ``Core.Sig) (toExpr sig) (expose := true))
  let decl : FnDecl :=
    { name, sym, params, result, sig, hasEnsures := false, extern? := some callee,
      declaredCost?, declaredStack?,
      effects := declared?.getD [name], caps := { gated := declared?.isSome }, labels }
  modifyEnv fun env => declExt.addEntry env decl
  if let some contract := ensures? then defineExternContract decl contract
  -- the triple of a call, which callers' specifications read: one event of the extern's name, and
  -- the contract's statement of its result where the event meets the contract
  if let some (some (stmt, proof), _) ← liftTermElabM (externTriple name decl) then
    let tripleName := rootIdent (name ++ `triple)
    withStdWP <| elabGenerated (← `(public theorem $tripleName : $stmt := $proof))
      [name ++ `triple]

/-- A program declared in this module: its entry and the modules whose units it links. This is
data. -/
structure DeclaredProgram where
  /-- the program's name, root and entry symbols -/
  entry : Link.ProgramEntry
  /-- the modules whose units the program links, in link order -/
  units : List Name
  /-- the contracts of the externs the program's proofs may assume, which the ledger lists -/
  externContracts : List Ledger.ExternContract := []
  /-- the Millipede root type -/
  root : MTy := .unit
  /-- the Lean name of the initialization function -/
  initName : Name := .anonymous
  /-- the Lean name of the step function -/
  stepName : Name := .anonymous

/-- The programs declared in this module and its imports, by name. A program is its entry and
the names of its units, so publishing it publishes no body. An importer keeps a program only from
the module that declares it. -/
initialize programExt :
  SimplePersistentEnvExtension (Name × DeclaredProgram) (NameMap DeclaredProgram) ←
  registerOwnedExtension
      { addEntryFn := fun m (n, p) => m.insert n p
        addImportedFn := fun _ => {} } fun env m (n, _) => definedIn env m n

/-- The list of modules whose units a program links. -/
syntax mpUnits := &" units " "[" ident,* "]"

/-- The trace invariant of a program, over its root and its trace. -/
syntax mpTrace := &" trace " term:max

/-- `mp program p units [A, B] (root : R) init f step g trace T invariant I` declares a reactor
program, with the trace invariant `T`. -/
syntax (name := mpProgram) "mp " "program " ident (mpUnits)? "(" ident " : " term ")" &" init "
  ident &" step " ident (mpTrace)? &" invariant " term : command

/-- `mp obligations p` assembles `p.meaning`, `p.contracts`, `p.specs`, `p.coreInvariant`,
`p.programSpecs`, `p.sources`, `p.contracts_eq` and `p.sourceObligations_of` from proved unit bridges
of the program `p`, failing with the first missing obligation if any function or unit is not
covered. -/
syntax (name := mpObligations) "mp " &"obligations " ident : command

/-- The C objects a build links before the program's units, as ELF relocatable files. -/
syntax mpCObjects := &" c " "[" str,* "]"

/-- The mark of a build that links units whose theorems are not all proved. -/
syntax mpUnproved := &" unproved"

/-- The target of a build, named as `Millipede.toolchainNamed?` names it. -/
syntax mpTarget := &" target " str

/-- `mp build p "path"` links the program `p` and writes the executable at `path`, the object of
its entry at `path.entry.o`, and the object of its `i`th instance at `path.inst<i>.o`. `mp build p "path" c ["sys.o"]` links the C objects first, and `mp build p "path" target "aarch64-linux"` builds for the target named, x86-64 Linux by default. -/
syntax (name := mpBuild) "mp " "build " ident str (mpCObjects)? (mpUnproved)? (mpTarget)? : command

/-- The declaration record of a reactor function, checked to have the signature
`(&mut root) → Unit`. -/
def reactorFn (id : Ident) (root : MTy) : CommandElabM FnDecl := do
  let some info ←
    liftCoreM (resolveFn? id) | throwErrorAt id "`{id.getId}` is not a Millipede function"
  let name := info.name
  unless info.params.map (·.2) == [.ref true root] && info.result == .unit do
    throwErrorAt id "`{name}` must have the signature (&mut {root.display}) → Unit"
  return info

deriving instance ToExpr for Link.ProgramEntry

/-- Define `p.Assumed`, the assumptions about the world that the program `p`'s proofs may make:
every event answers as the contract of each extern in `contracts` says. -/
def defineAssumed (name : Name) (contracts : List FnDecl) : CommandElabM Unit := do
  let e := mkIdent `__mp_e
  let parts ← contracts.toArray.mapM fun info => `($(mkCIdent (info.name ++ `Assumption)) $e)
  let body ←
    if parts.isEmpty then
      `(True)
    else
      parts.pop.foldrM (init := parts.back!) fun part acc => `($part ∧ $acc)
  let value ← `(fun ($e : Millipede.Event) => $body)
  let ty ← `(Millipede.Event → Prop)
  elabGenerated
      (←
        `(
public def $(rootIdent (name ++ `Assumed)) : $ty :=
$value))
      [name ++ `Assumed]
  checkGenerated (name ++ `Assumed) #[] value ty

/-- Define the trace invariant `p.TraceInvariant` of the program `p`, over its root of Lean type
`rootTy` and its trace, and the statement of its obligations, `p.TraceObligations`, over the
contracts of `init` and `step` (`Effect.ReactorTraces`). `Link.TraceObligations.ofReactor` reads
a proof of it as the obligations of the program's trace invariant over Core values. -/
def defineTraceObligations (name : Name) (rootTy traceInv : Term) (init step : FnDecl) :
    CommandElabM Unit := do
  for f in [init, step] do
    unless f.effectful && f.hasNormalForm do
      throwError "a trace invariant needs `{f.name}` to call an extern and state its trace \
        contract"
  let invTy ← `($rootTy → List Millipede.Event → Prop)
  elabGenerated
      (←
        `(
public def $(rootIdent (name ++ `TraceInvariant)) : $invTy :=
$traceInv))
      [name ++ `TraceInvariant]
  checkGenerated (name ++ `TraceInvariant) #[] traceInv invTy
  let contract (f : FnDecl) : CommandElabM Term :=
    `(({ pre := $(mkCIdent (f.name ++ `Pre)), post := $(mkCIdent (f.name ++ `Post)) } :
        Millipede.Effect.ReactorContract $rootTy))
  let obligations ←
    `(Millipede.Effect.ReactorTraces $(← contract init) $(← contract step)
          $(mkCIdent (name ++ `Assumed)) $(mkCIdent (name ++ `TraceInvariant)))
  elabGenerated
      (←
        `(
public def $(rootIdent (name ++ `TraceObligations)) : Prop :=
$obligations))
      [name ++ `TraceObligations]
  checkGenerated (name ++ `TraceObligations) #[] obligations (← `(Prop))

-- Program obligations assembly helpers below precede `elabMpProgram`.

/-- Step in a multi-unit `Sources` assembly: its generated bridge prefix, export symbol list,
private prefix, and imported Millipede signatures. This is data. -/
structure UnitStep where
  /-- namespace prefix carrying `extendMeaning`, `extendSpecs`, `contracts`, `Covers`, etc. -/
  prefixName : Name
  /-- expression of type `List String` naming the unit's public exports -/
  exportsExpr : Expr
  /-- the unit's public export symbol names -/
  exportSyms : List String
  /-- prefix `_private.<module>.0.` of the unit's private symbols -/
  privPrefix : String
  /-- imported Millipede signatures required by `unit_realizes` -/
  imports : List (String × Core.Sig)
  deriving Inhabited

/-- Elaborate an `MTy` into its Lean `Type` expression. -/
def mtyLeanExpr (ty : MTy) : TermElabM Expr := do
  Term.elabType (← ty.lean)

/-- Prove surjectivity `∀ w v, Core.Ty.admits w (Data.ty ty) v = true → ∃ a : ty, Data.toVal a = v`
for a Millipede data type `ty`, using `DataSurj` when available or unpacking derived structs and
enums recursively. -/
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
  let goalTy ← withLocalDeclD `__mp_w (tc ``Core.Width) fun w =>
    withLocalDeclD `__mp_v (tc ``Core.Val) fun v => do
      let adm := mkApp3 (tc ``Core.Ty.admits) w (mkApp2 (tc ``Data.ty) tyLean dataInst) v
      let hTy ← mkEq adm (tc ``Bool.true)
      let exPred ← withLocalDeclD `__mp_a tyLean fun a => do
        mkLambdaFVars #[a] (← mkEq (mkApp3 (tc ``Data.toVal) tyLean dataInst a) v)
      let existsExpr ← mkAppM ``Exists #[exPred]
      mkForallFVars #[w, v] (fnArrow hTy existsExpr)
  let layoutNames := collectLayoutLemmas env ty |>.eraseDups
  let layouts ← layoutNames.toArray.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  match ty with
  | .struct head fields =>
    unless env.contains (head.decl ++ `layout_ty) && env.contains (head.decl ++ `toVal_eq) do
      return none
    let some (.inductInfo indInfo) := env.find? head.decl | return none
    let some ctorName := indInfo.ctors.head? | return none
    let mut fSurjs : List Expr := []
    for (_, fty) in fields do
      let some fsurj ← proveValAdmitsSurj fty | return none
      fSurjs := fSurjs ++ [fsurj]
    let rec goStruct (idx : Nat) (vars : Array Expr) : TermElabM (Option Expr) := do
      if hlt : idx < fSurjs.length then
        let fs := fSurjs[idx]
        withLocalDeclD (Name.mkSimple s!"__mp_fs{idx}") (← inferType fs) fun fsVar =>
          goStruct (idx + 1) (vars.push fsVar)
      else
        let layoutId := mkCIdent (head.decl ++ `layout_ty)
        let toValId := mkCIdent (head.decl ++ `toVal_eq)
        let wId := mkIdent `__mp_w
        let vId := mkIdent `__mp_v
        let hId := mkIdent `__mp_h
        let vsId := mkIdent `__mp_vs
        let ctorId := mkCIdent ctorName
        let mut leafTacs : Array (TSyntax `tactic) := #[]
        leafTacs := leafTacs.push <| ← `(tactic|
          simp only [$layoutId:ident, Millipede.Meta.admits_struct_agg,
            Millipede.Meta.admitsAll_cons, Millipede.Meta.admitsAll_nil,
            Bool.and_eq_true, Bool.and_true] at $hId:ident)
        let mut xIds : Array Ident := #[]
        let mut hxRules : Array (TSyntax `Lean.Parser.Tactic.rwRule) := #[]
        for i in List.range fields.length do
          let vi := mkIdent (Name.mkSimple s!"__mp_v{i}")
          let xi := mkIdent (Name.mkSimple s!"__mp_x{i}")
          let hxi := mkIdent (Name.mkSimple s!"__mp_hx{i}")
          let fsi := mkIdent (Name.mkSimple s!"__mp_fs{i}")
          let hiTerm : Term ← if i + 1 == fields.length then `($hId) else `(($hId).1)
          leafTacs := leafTacs.push <| ← `(tactic|
            obtain ⟨$xi:ident, $hxi:ident⟩ := $fsi:ident $wId $vi
              (by (try simp only [$layouts,*]); exact $hiTerm))
          if i + 1 < fields.length then
            leafTacs := leafTacs.push <| ← `(tactic| replace $hId:ident := ($hId:ident).2)
          xIds := xIds.push xi
          hxRules := hxRules.push <| ← `(Lean.Parser.Tactic.rwRule| $hxi:term)
        let mkAppTerm ← if xIds.isEmpty then `($ctorId) else `($ctorId $xIds*)
        let toValRule ← `(Lean.Parser.Tactic.rwRule| $toValId:ident)
        let allRules := #[toValRule] ++ hxRules
        let mut vsTac ← `(tactic|
          cases $vsId:ident with
          | nil =>
            $leafTacs;*
            exact ⟨$mkAppTerm, by rw [$allRules,*]⟩
          | cons _ _ =>
            simp [$layoutId:ident, Millipede.Core.Ty.admits, Millipede.Core.TyList.admitsAll] at $hId:ident)
        for iRev in List.range fields.length do
          let i := fields.length - 1 - iRev
          let vi := mkIdent (Name.mkSimple s!"__mp_v{i}")
          vsTac ← `(tactic|
            cases $vsId:ident with
            | nil =>
              simp [$layoutId:ident, Millipede.Core.Ty.admits, Millipede.Core.TyList.admitsAll] at $hId:ident
            | cons $vi:ident $vsId:ident => $vsTac:tactic)
        let tac ← `(tactic| (
          intro $wId $vId $hId
          cases $vId:ident with
          | agg $vsId:ident => $vsTac:tactic
          | _ => simp [$layoutId:ident, Millipede.Core.Ty.admits] at $hId:ident))
        let bodyGoal ← mkForallFVars vars goalTy
        let fullTac ← if vars.isEmpty then pure tac
          else
            let varIds := (List.range vars.size).toArray.map fun i =>
              mkIdent (Name.mkSimple s!"__mp_fs{i}")
            `(tactic| (intro $varIds*; $tac:tactic))
        proveByTacticOpt bodyGoal fullTac
    let some fnExpr ← goStruct 0 #[] | return none
    return some (mkAppN fnExpr fSurjs.toArray)
  | .enum head ctors =>
    unless env.contains (head.decl ++ `layout_ty) && env.contains (head.decl ++ `instData) do
      return none
    let mut argSurjs : List (Option Expr) := []
    for (_, argTy?) in ctors do
      match argTy? with
      | none => argSurjs := argSurjs ++ [none]
      | some argTy =>
        let some asurj ← proveValAdmitsSurj argTy | return none
        argSurjs := argSurjs ++ [some asurj]
    let present : List (Nat × Expr) := argSurjs.zipIdx.filterMap fun (entry?, idx) =>
      entry?.map fun s => (idx, s)
    let rec goEnum (idx : Nat) (vars : Array Expr) : TermElabM (Option Expr) := do
      if hlt : idx < present.length then
        let (ctorIdx, asurj) := present[idx]
        withLocalDeclD (Name.mkSimple s!"__mp_as{ctorIdx}") (← inferType asurj) fun v =>
          goEnum (idx + 1) (vars.push v)
      else
        let layoutId := mkCIdent (head.decl ++ `layout_ty)
        let instDataId := mkCIdent (head.decl ++ `instData)
        let wId := mkIdent `__mp_w
        let vId := mkIdent `__mp_v
        let hId := mkIdent `__mp_h
        let tagId := mkIdent `__mp_tag
        let payId := mkIdent `__mp_pay
        let pId := mkIdent `__mp_p
        let hpId := mkIdent `__mp_hp
        let mut enumTac ← `(tactic|
          simp [$layoutId:ident, Millipede.Core.Ty.admits, Millipede.Core.TyList.admitsAt] at $hId:ident)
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
              let asi := mkIdent (Name.mkSimple s!"__mp_as{ctorIdx}")
              `(tactic| (
                simp only [$layoutId:ident, Millipede.Meta.admits_enum_val,
                  Millipede.Meta.admitsAt_cons_zero, Millipede.Meta.admitsAt_cons_succ] at $hId:ident
                obtain ⟨$pId:ident, $hpId:ident⟩ := $asi:ident $wId $payId
                  (by (try simp only [$layouts,*]); exact $hId:ident)
                exact ⟨$ctorId $pId, by simp [Millipede.Data.toVal, $instDataId:ident, $hpId:ident]⟩))
          enumTac ← `(tactic|
            cases $tagId:ident with
            | zero => $branchTac:tactic
            | succ $tagId:ident => $enumTac:tactic)
        let tac ← `(tactic| (
          intro $wId $vId $hId
          cases $vId:ident with
          | enum $tagId:ident $payId:ident => $enumTac:tactic
          | _ => simp [$layoutId:ident, Millipede.Core.Ty.admits] at $hId:ident))
        let bodyGoal ← mkForallFVars vars goalTy
        let fullTac ← if vars.isEmpty then pure tac
          else
            let varIds := present.toArray.map fun (ctorIdx, _) =>
              mkIdent (Name.mkSimple s!"__mp_as{ctorIdx}")
            `(tactic| (intro $varIds*; $tac:tactic))
        proveByTacticOpt bodyGoal fullTac
    let some fnExpr ← goEnum 0 #[] | return none
    return some (mkAppN fnExpr (present.map (·.2)).toArray)
  | _ => return none

/-- Prove `∀ w v, Core.Ty.admits w entryRoot v = true → ∃ r : R, Data.toVal r = v` for root
type `root`, aligning `Data.ty R` with `entryRoot` via `layout_ty` when needed. -/
def proveRootSurj (root : MTy) (entryRoot : Expr) : TermElabM (Option Expr) := do
  let env ← getEnv
  let some inner ← proveValAdmitsSurj root | return none
  let tyLean ← mtyLeanExpr root
  let dataInst ← synthInstance (mkApp (tc ``Data) tyLean)
  let layoutNames := collectLayoutLemmas env root |>.eraseDups
  let layouts ← layoutNames.toArray.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let goalTy ← withLocalDeclD `__mp_w (tc ``Core.Width) fun w =>
    withLocalDeclD `__mp_v (tc ``Core.Val) fun v => do
      let hTy ← mkEq (mkApp3 (tc ``Core.Ty.admits) w entryRoot v) (tc ``Bool.true)
      let exBody ← withLocalDeclD `__mp_r tyLean fun r => do
        mkLambdaFVars #[r] (← mkEq (mkApp3 (tc ``Data.toVal) tyLean dataInst r) v)
      mkForallFVars #[w, v] (fnArrow hTy (← mkAppM ``Exists #[exBody]))
  withLocalDeclD `__mp_inner (← inferType inner) fun innerVar => do
    let fId := mkIdent `__mp_inner
    let wId := mkIdent `__mp_w
    let vId := mkIdent `__mp_v
    let hId := mkIdent `__mp_h
    let fullGoal ← mkForallFVars #[innerVar] goalTy
    let tacFull ← `(tactic| (
      intro $fId $wId $vId $hId
      exact $fId $wId $vId (by (try simp only [$layouts,*]); exact $hId)))
    let some fullProof ← proveByTacticOpt fullGoal tacFull | return none
    return some (mkApp fullProof inner)

/-- Find a conjunct proof inside a right-nested `And` tree whose type satisfies `pred`. -/
partial def findConjProof? (proof : Expr) (pred : Expr → TermElabM Bool) :
    TermElabM (Option Expr) := do
  let ty ← inferType proof
  if ty.and?.isSome then
    if let some hit← findConjProof? (← mkAppM ``And.left #[proof]) pred then
      return some hit
    findConjProof? (← mkAppM ``And.right #[proof]) pred
  else if ← pred ty then
    return some proof
  else
    return none

/-- Prove `steps[idx].Covers finalContracts` by peeling later units' `contracts_preserves` over
symbols in `steps[idx]`'s exports or private prefix. -/
def proveStepCovers (steps : List UnitStep) (accs : List Expr) (idx : Nat) (finalContracts : Expr) :
    TermElabM Expr := do
  let step := steps[idx]!
  let n := steps.length
  let agreeProof ←
    withLocalDeclD `__mp_sym (tc ``String) fun sym => do
        let inPub ← mkEq (← mkAppM ``List.contains #[step.exportsExpr, sym]) (tc ``Bool.true)
        let inPriv ←
          mkEq (← mkAppM ``hasCharPrefix #[mkStrLit step.privPrefix, sym]) (tc ``Bool.true)
        withLocalDeclD `__mp_h (mkOr inPub inPriv) fun hDisj => do
            let mut eqProof ← kernelEqRefl (mkApp finalContracts sym) (mkApp accs[n]! sym)
            for jRev in List.range (n - 1 - idx) do
              let j := n - 1 - jRev
              let stepJ := steps[j]!
              let restJ := accs[j]!
              let notPubTy ←
                mkEq (mkApp (tc ``Bool.not) (← mkAppM ``List.contains #[stepJ.exportsExpr, sym]))
                    (tc ``Bool.true)
              let notPrivTy ←
                mkEq
                    (mkApp (tc ``Bool.not)
                      (← mkAppM ``hasCharPrefix #[mkStrLit stepJ.privPrefix, sym]))
                    (tc ``Bool.true)
              let hNotPub ←
                withLocalDeclD `__mp_lp inPub fun hInPub => do
                    let sPred ←
                      withLocalDeclD `__mp_s (tc ``String) fun s => do
                          mkLambdaFVars #[s]
                              (mkApp (tc ``Bool.not)
                                (← mkAppM ``List.contains #[stepJ.exportsExpr, s]))
                    let hAll ←
                      kernelDecideTrue
                          (← mkEq (← mkAppM ``List.all #[step.exportsExpr, sPred]) (tc ``Bool.true))
                    let inlProof :=
                      mkApp5 (tc ``contains_false_of_disjoint) step.exportsExpr stepJ.exportsExpr
                        sym hAll hInPub
                    withLocalDeclD `__mp_rp inPriv fun hInPriv => do
                        let pPred ←
                          withLocalDeclD `__mp_s (tc ``String) fun s => do
                              mkLambdaFVars #[s]
                                  (mkApp (tc ``Bool.not)
                                    (← mkAppM ``hasCharPrefix #[mkStrLit step.privPrefix, s]))
                        let hAllJ ←
                          kernelDecideTrue
                              (←
                                mkEq (← mkAppM ``List.all #[stepJ.exportsExpr, pPred])
                                    (tc ``Bool.true))
                        let inrProof :=
                          mkApp5 (tc ``not_contains_of_hasCharPrefix) stepJ.exportsExpr
                            (mkStrLit step.privPrefix) sym hAllJ hInPriv
                        mkLambdaFVars #[hInPub] inlProof >>= fun lamL =>
                            mkLambdaFVars #[hInPriv] inrProof >>= fun lamR =>
                              pure (mkApp6 (tc ``Or.elim) inPub inPriv notPubTy hDisj lamL lamR)
              let hNotPriv ←
                withLocalDeclD `__mp_lp inPub fun hInPub => do
                    let pPred ←
                      withLocalDeclD `__mp_s (tc ``String) fun s => do
                          mkLambdaFVars #[s]
                              (mkApp (tc ``Bool.not)
                                (← mkAppM ``hasCharPrefix #[mkStrLit stepJ.privPrefix, s]))
                    let hAll ←
                      kernelDecideTrue
                          (← mkEq (← mkAppM ``List.all #[step.exportsExpr, pPred]) (tc ``Bool.true))
                    let inlProof :=
                      mkApp5 (tc ``not_hasCharPrefix_of_mem_all) step.exportsExpr
                        (mkStrLit stepJ.privPrefix) sym hAll hInPub
                    withLocalDeclD `__mp_rp inPriv fun hInPriv => do
                        let pLit := mkStrLit step.privPrefix
                        let qLit := mkStrLit stepJ.privPrefix
                        let minExpr ←
                          mkAppM ``Min.min
                              #[← mkAppM ``List.length #[mkApp (tc ``strBytes) pLit],
                                ← mkAppM ``List.length #[mkApp (tc ``strBytes) qLit]]
                        let pTake ← mkAppM ``List.take #[minExpr, mkApp (tc ``strBytes) pLit]
                        let qTake ← mkAppM ``List.take #[minExpr, mkApp (tc ``strBytes) qLit]
                        let hDisjPref ←
                          kernelDecideTrue
                              (← mkEq (← mkAppM ``bne #[pTake, qTake]) (tc ``Bool.true))
                        let inrProof :=
                          mkApp5 (tc ``not_hasCharPrefix_of_disjoint) pLit qLit sym hDisjPref
                            hInPriv
                        mkLambdaFVars #[hInPub] inlProof >>= fun lamL =>
                            mkLambdaFVars #[hInPriv] inrProof >>= fun lamR =>
                              pure (mkApp6 (tc ``Or.elim) inPub inPriv notPrivTy hDisj lamL lamR)
              let presStep :=
                mkApp4 (tc (stepJ.prefixName ++ `contracts_preserves)) restJ sym hNotPub hNotPriv
              eqProof ← mkEqTrans eqProof presStep
            mkLambdaFVars #[sym, hDisj] eqProof
  return mkApp3 (tc (step.prefixName ++ `covers_of)) finalContracts accs[idx]! agreeProof

/-- Prove `specAccs[targetIdx] symStr = some { sig := expectedSig, contract := finalContracts symStr }`
from `steps[defIdx].extendSpecs_self` and peeling `extendSpecs_preserves` across
`steps[defIdx + 1 .. targetIdx - 1]`. -/
def proveSpecsAt (steps : List UnitStep) (specAccs : List Expr) (finalContracts : Expr)
    (defIdx targetIdx : Nat) (symStr : String) (expectedSig : Expr) : TermElabM (Option Expr) := do
  let stepK := steps[defIdx]!
  let selfConj :=
    mkApp2 (tc (stepK.prefixName ++ `extendSpecs_self)) finalContracts specAccs[defIdx]!
  let symLit := mkStrLit symStr
  let some selfHit ←
    findConjProof? selfConj fun ty => do
        let some (_, lhs, _) := ty.eq? | return false
        return lhs ==
            mkApp3 (tc (stepK.prefixName ++ `extendSpecs)) finalContracts specAccs[defIdx]!
              symLit | return none
  let some (_, _, rhsOpt) := (← inferType selfHit).eq? | return none
  let targetSpec := mkApp2 (tc ``Core.Spec.mk) expectedSig (mkApp finalContracts symLit)
  let targetOpt ← mkAppM ``Option.some #[targetSpec]
  let mut eqProof ← mkEqTrans selfHit (← kernelEqRefl rhsOpt targetOpt)
  for j in [defIdx + 1:targetIdx] do
    let stepJ := steps[j]!
    let hNotPub ←
      kernelDecideTrue
          (←
            mkEq (mkApp (tc ``Bool.not) (← mkAppM ``List.contains #[stepJ.exportsExpr, symLit]))
                (tc ``Bool.true))
    let hNotPriv ←
      kernelDecideTrue
          (←
            mkEq
                (mkApp (tc ``Bool.not)
                  (← mkAppM ``hasCharPrefix #[mkStrLit stepJ.privPrefix, symLit]))
                (tc ``Bool.true))
    let pres :=
      mkApp5 (tc (stepJ.prefixName ++ `extendSpecs_preserves)) finalContracts specAccs[j]! symLit
        hNotPub hNotPriv
    eqProof ← mkEqTrans pres eqProof
  return some eqProof

/-- Prove `finalContracts symStr = declCoreSpec.contract` from `stepK.covers_self`. -/
def proveContractEqFromCovers (stepK : UnitStep) (finalContracts hCovK : Expr) (symStr : String) :
    TermElabM (Option Expr) := do
  let selfConj := mkApp2 (tc (stepK.prefixName ++ `covers_self)) finalContracts hCovK
  let symLit := mkStrLit symStr
  findConjProof? selfConj fun ty => do
      let some (_, lhs, _) := ty.eq? | return false
      return lhs == mkApp finalContracts symLit

/-- Build `∀ r : R, preFn r → (finalContracts (entryProj entry)).requires w [Data.toVal r]` from
`hContractEq : finalContracts decl.sym = decl.coreSpec.contract`. -/
def buildCoreRequiresFn (rootTy dataInst entryExpr finalContracts w : Expr) (projName : Name)
    (decl : FnDecl) (hContractEq preFn : Expr) : TermElabM Expr :=
  withLocalDeclD `__mp_r rootTy fun r =>
    withLocalDeclD `__mp_hp (mkApp preFn r) fun hp => do
      let listV ← mkListLit (tc ``Core.Val) [mkApp3 (tc ``Data.toVal) rootTy dataInst r]
      let targetReq :=
        mkApp3 (tc ``Core.Contract.requires) (mkApp finalContracts (mkApp (tc projName) entryExpr))
          w listV
      let cReq :=
        mkApp3 (tc ``Core.Contract.requires)
          (mkApp (tc ``Core.Spec.contract) (tc (decl.name ++ `coreSpec))) w listV
      let pred ←
        withLocalDeclD `__mp_x rootTy fun x => do
            mkLambdaFVars #[x]
                (mkAnd
                  (←
                    mkEq listV
                        (← mkListLit (tc ``Core.Val) [mkApp3 (tc ``Data.toVal) rootTy dataInst x]))
                  (mkApp preFn x))
      let exTerm ←
        mkAppOptM ``Exists.intro
            #[some rootTy, some pred, some r, some (← mkAppM ``And.intro #[← mkEqRefl listV, hp])]
      let alignedC ← mkAppM ``Eq.mp #[← kernelEqRefl (← inferType exTerm) cReq, exTerm]
      let congrReq ←
        mkCongrFun
            (← mkCongrFun (← mkCongrArg (tc ``Core.Contract.requires) (← mkEqSymm hContractEq)) w)
            listV
      let inFinal ← mkAppM ``Eq.mp #[congrReq, alignedC]
      let castToEntry ← mkAppM ``Eq.mp #[← kernelEqRefl (← inferType inFinal) targetReq, inFinal]
      mkLambdaFVars #[r, hp] castToEntry

/-- Adapt a pure reactor function's `spec` and `coreSpec.contract.ensures` into the hypotheses
expected by `initEstablishes_pure` or `stepPreserves_pure`. -/
def buildPureReactorEns (rootTy dataInst entryExpr finalContracts w : Expr) (projName : Name)
    (decl : FnDecl) (hContractEq preFn : Expr) : TermElabM (Expr × Expr) := do
  let specFn := tc (decl.name ++ `spec)
  let hSpec ←
    withLocalDeclD `__mp_r rootTy fun r =>
        withLocalDeclD `__mp_hp (mkApp preFn r) fun hp => do
          let p ← mkAppM ``spec_is_some #[mkApp specFn r, hp]
          mkLambdaFVars #[r, hp] p
  let hEns ←
    withLocalDeclD `__mp_root (tc ``Core.Val) fun root =>
        withLocalDeclD `__mp_world (tc ``Millipede.World) fun world =>
          withLocalDeclD `__mp_res (tc ``Core.CallResult) fun res => do
            let listRoot ← mkListLit (tc ``Core.Val) [root]
            let hensTy :=
              mkApp5 (tc ``Core.Contract.ensures)
                (mkApp finalContracts (mkApp (tc projName) entryExpr)) w listRoot world res
            withLocalDeclD `__mp_hens hensTy fun hens => do
                let stepA ←
                  mkAppM ``Eq.mp
                      #[←
                          kernelEqRefl hensTy
                              (mkApp5 (tc ``Core.Contract.ensures)
                                (mkApp finalContracts (mkStrLit decl.sym)) w listRoot world res),
                        hens]
                let eqC ←
                  mkCongrFun
                      (←
                        mkCongrFun
                            (←
                              mkCongrFun
                                  (←
                                    mkCongrFun
                                        (← mkCongrArg (tc ``Core.Contract.ensures) hContractEq) w)
                                  listRoot)
                            world)
                      res
                let stepB ← mkAppM ``Eq.mp #[eqC, stepA]
                let body ←
                  if decl.hasEnsures then
                    do
                      let cEnsTy ← inferType stepB
                      let cEnsWhnf ← withTransparency .all (whnf cEnsTy)
                      let aligned ← kernelEqRefl cEnsTy cEnsWhnf
                      mkAppM ``And.left #[← mkAppM ``Eq.mp #[aligned, stepB]]
                  else
                    pure stepB
                let pTy := mkApp2 (tc ``Prod [.zero, .zero]) (tc ``Unit) rootTy
                let goalEns ←
                  withLocalDeclD `__mp_r rootTy fun r => do
                      withLocalDeclD `__mp_hlist
                          (←
                            mkEq listRoot
                                (←
                                  mkListLit (tc ``Core.Val)
                                      [mkApp3 (tc ``Data.toVal) rootTy dataInst r]))
                          fun hlist => do
                          withLocalDeclD `__mp_p pTy fun p => do
                              withLocalDeclD `__mp_hsome
                                  (← mkEq (mkApp (tc decl.name) r) (← mkAppM ``Option.some #[p]))
                                  fun hsome => do
                                  let resRhs :=
                                    mkApp3 (tc ``Core.CallResult.mk)
                                      (mkApp3 (tc ``Data.toVal) (tc ``Unit) (tc ``instDataUnit)
                                        (←
                                          mkAppOptM ``Prod.fst
                                              #[some (tc ``Unit), some rootTy, some p]))
                                      (←
                                        mkListLit (tc ``Core.Val)
                                            [mkApp3 (tc ``Data.toVal) rootTy dataInst
                                                (←
                                                  mkAppOptM ``Prod.snd
                                                      #[some (tc ``Unit), some rootTy, some p])])
                                      world
                                  mkForallFVars #[r, hlist, p, hsome] (← mkEq res resRhs)
                let finalBody ← mkAppM ``Eq.mp #[← kernelEqRefl (← inferType body) goalEns, body]
                mkLambdaFVars #[root, world, res, hens] finalBody
  return (hSpec, hEns)

/-- Adapt an effectful reactor function's `coreSpec.contract.ensures` into the normal-form witness
hypothesis expected by `initEstablishes_effect` or `stepPreserves_effect`. -/
def buildEffectReactorEns (rootTy dataInst entryExpr finalContracts w : Expr) (projName : Name)
    (decl : FnDecl) (hContractEq : Expr) : TermElabM Expr :=
  withLocalDeclD `__mp_root (tc ``Core.Val) fun root =>
    withLocalDeclD `__mp_world (tc ``Millipede.World) fun world =>
      withLocalDeclD `__mp_res (tc ``Core.CallResult) fun res => do
        let listRoot ← mkListLit (tc ``Core.Val) [root]
        let hensTy :=
          mkApp5 (tc ``Core.Contract.ensures) (mkApp finalContracts (mkApp (tc projName) entryExpr))
            w listRoot world res
        withLocalDeclD `__mp_hens hensTy fun hens => do
            let stepA ←
              mkAppM ``Eq.mp
                  #[←
                      kernelEqRefl hensTy
                          (mkApp5 (tc ``Core.Contract.ensures)
                            (mkApp finalContracts (mkStrLit decl.sym)) w listRoot world res),
                    hens]
            let eqC ←
              mkCongrFun
                  (←
                    mkCongrFun
                        (←
                          mkCongrFun
                              (←
                                mkCongrFun (← mkCongrArg (tc ``Core.Contract.ensures) hContractEq)
                                    w)
                              listRoot)
                        world)
                  res
            let stepB ← mkAppM ``Eq.mp #[eqC, stepA]
            let pTy := mkApp2 (tc ``Prod [.zero, .zero]) (tc ``Unit) rootTy
            let evTy := mkApp (tc ``List [.zero]) (tc ``Millipede.Event)
            let targetTy ←
              withLocalDeclD `__mp_r rootTy fun r => do
                  withLocalDeclD `__mp_hlist
                      (←
                        mkEq listRoot
                            (←
                              mkListLit (tc ``Core.Val)
                                  [mkApp3 (tc ``Data.toVal) rootTy dataInst r]))
                      fun hlist => do
                      withLocalDeclD `__mp_hp (mkApp (tc (decl.name ++ `Pre)) r) fun hp => do
                          let exEv ←
                            withLocalDeclD `__mp_b pTy fun b => do
                                let evPred ←
                                  withLocalDeclD `__mp_ev evTy fun ev => do
                                      let encL ←
                                        mkAppM ``Prod.mk
                                            #[mkApp3 (tc ``Data.toVal) (tc ``Unit)
                                                (tc ``instDataUnit)
                                                (←
                                                  mkAppOptM ``Prod.fst
                                                      #[some (tc ``Unit), some rootTy, some b]),
                                              ←
                                                mkListLit (tc ``Core.Val)
                                                    [mkApp3 (tc ``Data.toVal) rootTy dataInst
                                                        (←
                                                          mkAppOptM ``Prod.snd
                                                              #[some (tc ``Unit), some rootTy,
                                                                some b])]]
                                      let encR ←
                                        mkAppM ``Prod.mk
                                            #[mkApp (tc ``Core.CallResult.result) res,
                                              mkApp (tc ``Core.CallResult.finals) res]
                                      let e1 ← mkEq encL encR
                                      let e2 ←
                                        mkEq (mkApp (tc ``Core.CallResult.world) res)
                                            (← mkAppM ``HAppend.hAppend #[world, ev])
                                      let e3 :=
                                        mkAppN (tc (decl.name ++ `Post))
                                          #[r,
                                            ←
                                              mkAppOptM ``Prod.fst
                                                  #[some (tc ``Unit), some rootTy, some b],
                                            ←
                                              mkAppOptM ``Prod.snd
                                                  #[some (tc ``Unit), some rootTy, some b],
                                            world, ev, w]
                                      mkLambdaFVars #[ev] (mkAnd e1 (mkAnd e2 e3))
                                mkLambdaFVars #[b] (← mkAppM ``Exists #[evPred])
                          mkForallFVars #[r, hlist, hp] (← mkAppM ``Exists #[exEv])
            let aligned ← kernelEqRefl (← inferType stepB) targetTy
            mkLambdaFVars #[root, world, res, hens] (← mkAppM ``Eq.mp #[aligned, stepB])

/-- Introduce obligation hypotheses `rem` in context before running `mkBody`. -/
partial def withObligationHyps (tcVar : Expr) (rem : List (Name × (Expr → TermElabM Expr)))
    (bound : Std.HashMap Name Expr) (fvars : Array Expr)
    (mkBody : Std.HashMap Name Expr → Array Expr → TermElabM (Expr × Expr)) :
    TermElabM (Expr × Expr) := do
  match rem with
  | (hName, mkTy) :: rest =>
    let hTy ← mkTy tcVar
    withLocalDeclD hName hTy fun hv =>
        withObligationHyps tcVar rest (bound.insert hName hv) (fvars.push hv) mkBody
  | [] =>
    mkBody bound fvars

/-- Build the unit-level `Sources` bridges, `meaning`/`contracts`/`specs`/`programSpecs`/`sources`,
`contracts_eq` and `sourceObligations_of` for the declared program `name`. Throws an explicit error
if any obligation or unit bridge is missing. -/
def buildProgramBridge (name : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some declared := (programExt.getState env).find? name
    | throwError "`{name}` is not a declared Millipede program"
  if env.contains (name ++ `sourceObligations_of) then
    return ()
  let linkRequired :=
    [`Millipede.Link.ProgramSpecs, `Millipede.Link.ProgramSpecs.mk, `Millipede.Link.Sources,
      `Millipede.Link.Sources.empty, `Millipede.Link.Sources.add, `Millipede.Link.FnsRealize,
      `Millipede.Link.extendSpecs, `Millipede.Link.importSpecs, `Millipede.Link.calleeSpecs,
      `Millipede.Link.fnSpec, `Millipede.Link.SourceObligations,
      `Millipede.Link.SourceObligations.mk]
  unless linkRequired.all env.contains do
    throwError "cannot build `{name}` obligations: import `Millipede.Link.Headline` \
      (e.g. via `Millipede.Link.Traces` or `Millipede.Link.Compose`)"
  let some initDecl := findFn? env declared.initName
    | throwError "`{declared.initName}` is not a Millipede function"
  let some stepDecl := findFn? env declared.stepName
    | throwError "`{declared.stepName}` is not a Millipede function"
  let listed := declared.units.dropLast
  unless declared.units.eraseDups.length == declared.units.length do
    throwError "`{name}` lists duplicate units in `units [...]`"
  let mut steps : List UnitStep := []
  for uMod in listed do
    let some uPub := findUnit? env uMod
      | throwError "module `{uMod}` publishes no `mp unit`"
    unless env.contains (uMod ++ `unit_realizes) do
      throwError "unit `{uMod}` has no proved `unit_realizes` bridge (it may have unproved functions \
        or unsupported generics)"
    let exportsExpr ←
      liftTermElabM do
          mkAppM ``List.map
              #[tc ``Core.Decl.name, mkApp (tc ``Core.Interface.exports) (tc (uMod ++ `interface))]
    steps :=
      steps ++
        [{  prefixName := uMod
            exportsExpr
            exportSyms := uPub.interface.exports.map (·.name)
            privPrefix := s!"_private.{uMod}.0."
            imports := uPub.sourceImports }]
  let curFns := moduleFns env
  let curPubSyms := curFns.filter (!isPrivateName ·.name) |>.map (·.sym)
  let curStep ←
    if env.contains (env.mainModule ++ `unit_realizes) then
      let some uCur := findUnit? env env.mainModule
        | throwError "current module `{env.mainModule}` has `unit_realizes` without `unitExt`"
      let exportsExpr ←
        liftTermElabM do
            mkAppM ``List.map
                #[tc ``Core.Decl.name,
                  mkApp (tc ``Core.Interface.exports) (tc (env.mainModule ++ `interface))]
      pure {
            prefixName := env.mainModule
            exportsExpr
            exportSyms := uCur.interface.exports.map (·.name)
            privPrefix := s!"_private.{env.mainModule}.0."
            imports := uCur.sourceImports }
    else
      unless (unprovedFns env).isEmpty do
        throwError "current module still has unproved functions: {unprovedFns env}"
      let coreModule ← liftCoreM currentModule
      let curPrefix := name ++ `_cur
      let exportsName := name ++ `_curExports
      liftTermElabM do
          unless (← getEnv).contains exportsName do
            addMpDef exportsName (mkApp (tc ``List [.zero]) (tc ``String)) (toExpr curPubSyms)
                (expose := true)
      let exportsExpr := tc exportsName
      let curPriv := s!"_private.{env.mainModule}.0."
      let some bridge ←
        liftTermElabM (publishUnitBridge curPrefix exportsExpr coreModule curFns curPriv) |
        throwError "cannot build unit bridge for current module `{env.mainModule}` \
            (check that all functions are proved and non-generic)"
      pure {
            prefixName := curPrefix
            exportsExpr
            exportSyms := curPubSyms
            privPrefix := curPriv
            imports := bridge.imports }
  steps := steps ++ [curStep]
  let some initDefIdx := steps.findIdx? (·.exportSyms.contains declared.entry.init)
    | throwError "`{declared.entry.init}` is not a public export of `{name}`'s units"
  let some stepDefIdx := steps.findIdx? (·.exportSyms.contains declared.entry.step)
    | throwError "`{declared.entry.step}` is not a public export of `{name}`'s units"
  let some surjProof ← liftTermElabM (proveRootSurj declared.root (toExpr declared.entry.root)) |
    throwError "cannot automatically prove core-value surjectivity (`DataSurj`) for root type \
        `{declared.root.display}`"
  liftTermElabM do
      let envNow ← getEnv
      let widthTy := tc ``Core.Width
      let envFnTy := fnArrow (tc ``Millipede.Oracle) (tc ``Core.Env)
      let contractMapTy := fnArrow (tc ``String) (tc ``Core.Contract)
      let emptyContract :=
        mkApp2 (tc ``Core.Contract.mk)
          (←
            withLocalDeclD `__mp_w widthTy fun w =>
                withLocalDeclD `__mp_args (mkApp (tc ``List [.zero]) (tc ``Core.Val)) fun args =>
                  mkLambdaFVars #[w, args] (tc ``False))
          (←
            withLocalDeclD `__mp_w widthTy fun w =>
                withLocalDeclD `__mp_args (mkApp (tc ``List [.zero]) (tc ``Core.Val)) fun args =>
                  withLocalDeclD `__mp_tr (tc ``Millipede.World) fun tr =>
                    withLocalDeclD `__mp_r (tc ``Core.CallResult) fun r =>
                      mkLambdaFVars #[w, args, tr, r] (tc ``False))
      let baseContract ←
        withLocalDeclD `__mp_sym (tc ``String) fun sym => mkLambdaFVars #[sym] emptyContract
      let mut contractAccs : List Expr := [baseContract]
      for step in steps do
        contractAccs :=
          contractAccs ++ [mkApp (tc (step.prefixName ++ `contracts)) contractAccs.getLast!]
      let contractsName := name ++ `contracts
      addStatement contractsName contractMapTy contractAccs.getLast! (expose := false)
          (noncomputable_ := true)
      let finalContracts := tc contractsName
      let emptyEnv ←
        withLocalDeclD `__mp_o (tc ``Millipede.Oracle) fun o =>
            withLocalDeclD `__mp_s (tc ``String) fun s =>
              withLocalDeclD `__mp_args (mkApp (tc ``List [.zero]) (tc ``Core.Val)) fun args =>
                withLocalDeclD `__mp_tr (tc ``Millipede.World) fun tr => do
                  mkLambdaFVars #[o, s, args, tr]
                      (← mkAppOptM ``Option.none #[tc ``Core.CallResult])
      let meaningName := name ++ `meaning
      let meaningTy := fnArrow widthTy envFnTy
      let meaningVal ←
        withLocalDeclD `__mp_w widthTy fun w => do
            let mut m := emptyEnv
            for step in steps do
              m := mkApp2 (tc (step.prefixName ++ `extendMeaning)) w m
            mkLambdaFVars #[w] m
      addStatement meaningName meaningTy meaningVal (expose := false) (noncomputable_ := true)
      let emptySpecs ←
        withLocalDeclD `__mp_sym (tc ``String) fun sym => do
            mkLambdaFVars #[sym] (← mkAppOptM ``Option.none #[tc ``Core.Spec])
      let mut specAccs : List Expr := [emptySpecs]
      for step in steps do
        specAccs :=
          specAccs ++
            [mkApp2 (tc (step.prefixName ++ `extendSpecs)) finalContracts specAccs.getLast!]
      let specsName := name ++ `specs
      addStatement specsName (tc ``Core.Specs) specAccs.getLast! (expose := false)
          (noncomputable_ := true)
      let rootTy ← mtyLeanExpr declared.root
      let dataInst ← synthInstance (mkApp (tc ``Data) rootTy)
      let invConst := tc (name ++ `Invariant)
      let coreInvName := name ++ `coreInvariant
      let coreInvTy := fnArrow (tc ``Core.Val) (mkSort .zero)
      let coreInvVal ←
        withLocalDeclD `__mp_val (tc ``Core.Val) fun val =>
            mkLambdaFVars #[val] (mkApp4 (tc ``coreInvariant) rootTy dataInst invConst val)
      addStatement coreInvName coreInvTy coreInvVal (expose := true) (noncomputable_ := false)
      let progSpecsName := name ++ `programSpecs
      let progSpecsVal :=
        mkApp3 (tc `Millipede.Link.ProgramSpecs.mk) finalContracts (tc specsName) (tc coreInvName)
      addStatement progSpecsName (tc `Millipede.Link.ProgramSpecs) progSpecsVal (expose := true)
          (noncomputable_ := true)
      let coversList ←
        (List.range steps.length).mapM fun i => proveStepCovers steps contractAccs i finalContracts
      -- `p.sources`
      let sourcesName := name ++ `sources
      let sourcesTy ←
        withLocalDeclD `__mp_w widthTy fun w =>
            mkForallFVars #[w]
              (mkApp4 (tc `Millipede.Link.Sources) w finalContracts (mkApp (tc meaningName) w)
                (tc specsName))
      let sourcesVal ←
        withLocalDeclD `__mp_w widthTy fun w => do
            let coreFnTy := tc ``Core.Fn
            let listFnTy := mkApp (tc ``List [.zero]) coreFnTy
            let specsTy := tc ``Core.Specs
            let motiveFn ←
              withLocalDeclD `__mp_fns listFnTy fun fns =>
                  withLocalDeclD `__mp_sp specsTy fun sp => do
                    let lhs := mkApp4 (tc ``UnitFnsRealize) w finalContracts sp fns
                    let rhs := mkApp4 (tc `Millipede.Link.FnsRealize) w finalContracts sp fns
                    mkLambdaFVars #[fns] (← mkForallFVars #[sp] (fnArrow lhs rhs))
            let hNil ←
              withLocalDeclD `__mp_sp specsTy fun sp => do
                  let nilList ← mkListLit coreFnTy []
                  withLocalDeclD `__mp_h (mkApp4 (tc ``UnitFnsRealize) w finalContracts sp nilList)
                      fun h => do
                      let targetNil :=
                        mkApp4 (tc `Millipede.Link.FnsRealize) w finalContracts sp nilList
                      let prf ←
                        mkAppM ``Eq.mp #[← kernelEqRefl (tc ``True) targetNil, tc ``True.intro]
                      mkLambdaFVars #[sp, h] prf
            let hCons ←
              withLocalDeclD `__mp_f coreFnTy fun f =>
                  withLocalDeclD `__mp_rest listFnTy fun rest =>
                    withLocalDeclD `__mp_ih (mkApp motiveFn rest) fun ih =>
                      withLocalDeclD `__mp_sp specsTy fun sp => do
                        let consList ← mkAppM ``List.cons #[f, rest]
                        withLocalDeclD `__mp_h
                            (mkApp4 (tc ``UnitFnsRealize) w finalContracts sp consList) fun h => do
                            let h1 ← mkAppM ``And.left #[h]
                            let h2 ← mkAppM ``And.right #[h]
                            let singletonF ← mkListLit coreFnTy [f]
                            let stepSp :=
                              mkApp3 (tc `Millipede.Link.extendSpecs) finalContracts sp singletonF
                            let tailPrf := mkApp2 ih stepSp h2
                            let pairPrf ← mkAppM ``And.intro #[h1, tailPrf]
                            let targetTy :=
                              mkApp4 (tc `Millipede.Link.FnsRealize) w finalContracts sp consList
                            let aligned ←
                              mkAppM ``Eq.mp
                                  #[← kernelEqRefl (← inferType pairPrf) targetTy, pairPrf]
                            mkLambdaFVars #[f, rest, ih, sp, h] aligned
            let convFn := mkApp4 (tc ``List.rec [.zero, .zero]) coreFnTy motiveFn hNil hCons
            let mut curMeaning := emptyEnv
            let mut srcProof ←
              mkAppOptM `Millipede.Link.Sources.empty #[some w, some finalContracts]
            for (step, idx) in steps.zipIdx do
              let hCov := coversList[idx]!
              let nextMeaning := mkApp2 (tc (step.prefixName ++ `extendMeaning)) w curMeaning
              let argsBase := #[w, finalContracts, curMeaning, specAccs[idx]!, hCov]
              let hEx ←
                if step.imports.isEmpty then
                  pure <| mkAppN (tc (step.prefixName ++ `unit_realizes)) argsBase
                else
                  do
                    let mut impSpecsList : List Expr := []
                    let mut impContractsList : List Expr := []
                    for (impSym, impSig) in step.imports do
                      let some defIdx := (steps.take idx).findIdx? (·.exportSyms.contains impSym)
                        | throwError "import `{impSym}` of `{step.prefixName}` was not found in earlier units"
                      let some spProof ←
                        proveSpecsAt steps specAccs finalContracts defIdx idx impSym
                            (toExpr
                              impSig) | throwError "cannot resolve spec of imported `{impSym}` in `{step.prefixName}`"
                      let some hcProof ←
                        proveContractEqFromCovers steps[defIdx]! finalContracts coversList[defIdx]!
                            impSym | throwError "cannot resolve contract of imported `{impSym}` in `{step.prefixName}`"
                      impSpecsList := impSpecsList ++ [spProof]
                      impContractsList := impContractsList ++ [hcProof]
                    pure <|
                        mkAppN (tc (step.prefixName ++ `unit_realizes))
                          (argsBase ++ #[← conjIntro impSpecsList, ← conjIntro impContractsList])
              let exTy ← inferType hEx
              unless exTy.isAppOfArity ``Exists 2 do
                throwError "unexpected `unit_realizes` conclusion"
              let exPred := exTy.appArg!
              let goalNext :=
                mkApp4 (tc `Millipede.Link.Sources) w finalContracts nextMeaning specAccs[idx + 1]!
              let stepFn ←
                withLocalDeclD `__mp_mod (tc ``Core.Module) fun mod => do
                    let conjTy := exPred.beta #[mod]
                    withLocalDeclD `__mp_hconj conjTy fun hConj => do
                        let hEqM ← conjProj hConj 0 4
                        let hEqS ← conjProj hConj 1 4
                        let hImp ← conjProj hConj 2 4
                        let hFns ← conjProj hConj 3 4
                        let modFns := mkApp (tc ``Core.Module.fns) mod
                        let modImports := mkApp (tc ``Core.Module.imports) mod
                        let impSpecsMod :=
                          mkApp2 (tc `Millipede.Link.importSpecs) finalContracts modImports
                        let hLinkFns := mkApp3 convFn modFns impSpecsMod hFns
                        let impResolveTarget ←
                          withLocalDeclD `__mp_sym (tc ``String) fun sym =>
                              withLocalDeclD `__mp_sp (tc ``Core.Spec) fun sp => do
                                mkForallFVars #[sym, sp]
                                    (fnArrow
                                      (←
                                        mkEq
                                            (mkApp3 (tc `Millipede.Link.importSpecs) finalContracts
                                              modImports sym)
                                            (← mkAppM ``Option.some #[sp]))
                                      (←
                                        mkEq (mkApp specAccs[idx]! sym)
                                            (← mkAppM ``Option.some #[sp])))
                        let hImpAligned ←
                          mkAppM ``Eq.mp #[← kernelEqRefl (← inferType hImp) impResolveTarget, hImp]
                        let rawAdd :=
                          mkAppN (tc `Millipede.Link.Sources.add)
                            #[w, finalContracts, curMeaning, specAccs[idx]!, mod, srcProof,
                              hImpAligned, hLinkFns]
                        let eq1 ←
                          mkCongrArg (mkApp2 (tc `Millipede.Link.Sources) w finalContracts)
                              (← mkEqSymm hEqM)
                        let hEqSSym ← mkEqSymm hEqS
                        let lhsLink :=
                          mkApp3 (tc `Millipede.Link.extendSpecs) finalContracts specAccs[idx]!
                            modFns
                        let hEqSLink ←
                          mkEqTrans (← kernelEqRefl lhsLink (← eqLhsOf hEqSSym)) hEqSSym
                        let eqTotal ← mkCongr eq1 hEqSLink
                        let stepBody ← mkAppM ``Eq.mp #[eqTotal, rawAdd]
                        mkLambdaFVars #[mod, hConj] stepBody
              srcProof ←
                mkAppOptM ``Exists.elim
                    #[some (tc ``Core.Module), some exPred, some goalNext, some hEx, some stepFn]
              curMeaning := nextMeaning
            let goalHere :=
              mkApp4 (tc `Millipede.Link.Sources) w finalContracts (mkApp (tc meaningName) w)
                (tc specsName)
            let aligned ← kernelEqRefl (← inferType srcProof) goalHere
            mkLambdaFVars #[w] (← mkAppM ``Eq.mp #[aligned, srcProof])
      addPublicTheorem sourcesName sourcesTy sourcesVal
      -- `p.contracts_eq`
      let some hInitContract ←
        proveContractEqFromCovers steps[initDefIdx]! finalContracts coversList[initDefIdx]!
            declared.entry.init | throwError "cannot prove `contracts` equality for `{declared.entry.init}`"
      let some hStepContract ←
        proveContractEqFromCovers steps[stepDefIdx]! finalContracts coversList[stepDefIdx]!
            declared.entry.step | throwError "cannot prove `contracts` equality for `{declared.entry.step}`"
      let contractsEqName := name ++ `contracts_eq
      let contractsEqVal ← conjIntro [hInitContract, hStepContract]
      addPublicTheorem contractsEqName (← inferType contractsEqVal) contractsEqVal
      -- `p.sourceObligations_of`
      let entryExpr := tc name
      let reactorSigExpr := mkApp (tc ``Link.ProgramEntry.reactorSig) entryExpr
      let some initSpecRaw ←
        proveSpecsAt steps specAccs finalContracts initDefIdx steps.length declared.entry.init
            reactorSigExpr | throwError "cannot resolve `{declared.entry.init}` in `{specsName}`"
      let some stepSpecRaw ←
        proveSpecsAt steps specAccs finalContracts stepDefIdx steps.length declared.entry.step
            reactorSigExpr | throwError "cannot resolve `{declared.entry.step}` in `{specsName}`"
      let trivialPred ← withLocalDeclD `__mp_r rootTy fun r => mkLambdaFVars #[r] (tc ``True)
      let initPre := tc (initDecl.name ++ `Pre)
      let stepPre := tc (stepDecl.name ++ `Pre)
      let initPreTrivial ← withTransparency .all (isDefEq initPre trivialPred)
      let stepPreTrivial ← withTransparency .all (isDefEq stepPre trivialPred)
      let invTrivial ← withTransparency .all (isDefEq invConst trivialPred)
      let hyps : List (Name × (Expr → TermElabM Expr)) := []
      let mut hyps := hyps
      unless initPreTrivial do
        let ty ← withLocalDeclD `__mp_r rootTy fun r => mkForallFVars #[r] (mkApp initPre r)
        let tyFn : Expr → TermElabM Expr := fun _ => pure ty
        hyps := hyps ++ [(`initRequires, tyFn)]
      unless stepPreTrivial do
        let ty ←
          withLocalDeclD `__mp_r rootTy fun r =>
              mkForallFVars #[r] (fnArrow (mkApp invConst r) (mkApp stepPre r))
        let tyFn : Expr → TermElabM Expr := fun _ => pure ty
        hyps := hyps ++ [(`stepRequires, tyFn)]
      unless invTrivial do
        if !initDecl.effectful then
          if envNow.contains (name ++ `InitEstablishes) then
            let tyFn : Expr → TermElabM Expr := fun _ => pure (tc (name ++ `InitEstablishes))
            hyps := hyps ++ [(`initEstablishes, tyFn)]
          else
            let pTy := mkApp2 (tc ``Prod [.zero, .zero]) (tc ``Unit) rootTy
            let ty ←
              withLocalDeclD `__mp_r rootTy fun r =>
                  withLocalDeclD `__mp_r' pTy fun r' => do
                    let hEq ← mkEq (mkApp (tc initDecl.name) r) (← mkAppM ``Option.some #[r'])
                    let snd ← mkAppOptM ``Prod.snd #[some (tc ``Unit), some rootTy, some r']
                    mkForallFVars #[r, r'] (fnArrow hEq (mkApp invConst snd))
            let tyFn : Expr → TermElabM Expr := fun _ => pure ty
            hyps := hyps ++ [(`initEstablishes, tyFn)]
        else
          let postFn := tc (initDecl.name ++ `Post)
          let tyFn : Expr → TermElabM Expr := fun tcVar =>
            withLocalDeclD `__mp_r rootTy fun r =>
              withLocalDeclD `__mp_r' rootTy fun r' =>
                withLocalDeclD `__mp_world (tc ``Millipede.World) fun world =>
                  withLocalDeclD `__mp_ev (mkApp (tc ``List [.zero]) (tc ``Millipede.Event))
                    fun ev => do
                    let hPre := mkApp initPre r
                    let hPost :=
                      mkAppN postFn
                        #[r, tc ``Unit.unit, r', world, ev, mkApp (tc ``Toolchain.width) tcVar]
                    let cutSnd ←
                      mkAppM ``Prod.snd
                          #[mkApp2 (tc ``Link.Reactor.cutAtExit)
                              (mkApp (tc ``Toolchain.exits) tcVar) ev]
                    let hCont ← mkEq cutSnd (tc ``Bool.false)
                    mkForallFVars #[r, r', world, ev]
                        (fnArrow hPre (fnArrow hPost (fnArrow hCont (mkApp invConst r'))))
          hyps := hyps ++ [(`initEstablishes, tyFn)]
        if !stepDecl.effectful then
          if envNow.contains (name ++ `StepPreserves) then
            let tyFn : Expr → TermElabM Expr := fun _ => pure (tc (name ++ `StepPreserves))
            hyps := hyps ++ [(`stepPreserves, tyFn)]
          else
            let pTy := mkApp2 (tc ``Prod [.zero, .zero]) (tc ``Unit) rootTy
            let ty ←
              withLocalDeclD `__mp_r rootTy fun r =>
                  withLocalDeclD `__mp_r' pTy fun r' => do
                    let hInv := mkApp invConst r
                    let hEq ← mkEq (mkApp (tc stepDecl.name) r) (← mkAppM ``Option.some #[r'])
                    let snd ← mkAppOptM ``Prod.snd #[some (tc ``Unit), some rootTy, some r']
                    mkForallFVars #[r, r'] (fnArrow hInv (fnArrow hEq (mkApp invConst snd)))
            let tyFn : Expr → TermElabM Expr := fun _ => pure ty
            hyps := hyps ++ [(`stepPreserves, tyFn)]
        else
          let postFn := tc (stepDecl.name ++ `Post)
          let tyFn : Expr → TermElabM Expr := fun tcVar =>
            withLocalDeclD `__mp_r rootTy fun r =>
              withLocalDeclD `__mp_r' rootTy fun r' =>
                withLocalDeclD `__mp_world (tc ``Millipede.World) fun world =>
                  withLocalDeclD `__mp_ev (mkApp (tc ``List [.zero]) (tc ``Millipede.Event))
                    fun ev => do
                    let hInv := mkApp invConst r
                    let hPost :=
                      mkAppN postFn
                        #[r, tc ``Unit.unit, r', world, ev, mkApp (tc ``Toolchain.width) tcVar]
                    let cutSnd ←
                      mkAppM ``Prod.snd
                          #[mkApp2 (tc ``Link.Reactor.cutAtExit)
                              (mkApp (tc ``Toolchain.exits) tcVar) ev]
                    let hCont ← mkEq cutSnd (tc ``Bool.false)
                    mkForallFVars #[r, r', world, ev]
                        (fnArrow hInv (fnArrow hPost (fnArrow hCont (mkApp invConst r'))))
          hyps := hyps ++ [(`stepPreserves, tyFn)]
      let obName := name ++ `sourceObligations_of
      let obProof ←
        withLocalDecl `toolchain .implicit (tc ``Millipede.Toolchain) fun tcVar =>
            withObligationHyps tcVar hyps {} #[] fun bound fvars => do
              let w := mkApp (tc ``Toolchain.width) tcVar
              let exits := mkApp (tc ``Toolchain.exits) tcVar
              let hFunctions := mkApp (tc sourcesName) w
              let hInitSpec ←
                mkAppM ``Eq.mp
                    #[←
                        kernelEqRefl (← inferType initSpecRaw)
                            (←
                              mkEq
                                  (mkApp (tc specsName)
                                    (mkApp (tc ``Link.ProgramEntry.init) entryExpr))
                                  (←
                                    mkAppM ``Option.some
                                        #[mkApp2 (tc ``Core.Spec.mk) reactorSigExpr
                                            (mkApp finalContracts
                                              (mkApp (tc ``Link.ProgramEntry.init) entryExpr))])),
                      initSpecRaw]
              let hStepSpec ←
                mkAppM ``Eq.mp
                    #[←
                        kernelEqRefl (← inferType stepSpecRaw)
                            (←
                              mkEq
                                  (mkApp (tc specsName)
                                    (mkApp (tc ``Link.ProgramEntry.step) entryExpr))
                                  (←
                                    mkAppM ``Option.some
                                        #[mkApp2 (tc ``Core.Spec.mk) reactorSigExpr
                                            (mkApp finalContracts
                                              (mkApp (tc ``Link.ProgramEntry.step) entryExpr))])),
                      stepSpecRaw]
              let hInitPre : Expr ←
                match bound.get? `initRequires with
                | some v =>
                  pure v
                | none =>
                  withLocalDeclD `__mp_r rootTy fun r => do
                      let rhs ← mkLambdaFVars #[r] (tc ``True.intro)
                      let tgt ←
                        withLocalDeclD `__mp_r' rootTy fun r' =>
                            mkForallFVars #[r'] (mkApp initPre r')
                      mkAppM ``Eq.mp #[← kernelEqRefl (← inferType rhs) tgt, rhs]
              let hStepPre : Expr ←
                match bound.get? `stepRequires with
                | some v =>
                  pure v
                | none =>
                  withLocalDeclD `__mp_r rootTy fun r =>
                      withLocalDeclD `__mp_hi (mkApp invConst r) fun hi => do
                        let rhs ← mkLambdaFVars #[r, hi] (tc ``True.intro)
                        let tgt ←
                          withLocalDeclD `__mp_r' rootTy fun r' =>
                              mkForallFVars #[r'] (fnArrow (mkApp invConst r') (mkApp stepPre r'))
                        mkAppM ``Eq.mp #[← kernelEqRefl (← inferType rhs) tgt, rhs]
              let hInitReqFn ←
                buildCoreRequiresFn rootTy dataInst entryExpr finalContracts w
                    ``Link.ProgramEntry.init initDecl hInitContract initPre
              let hStepReqFn ←
                buildCoreRequiresFn rootTy dataInst entryExpr finalContracts w
                    ``Link.ProgramEntry.step stepDecl hStepContract stepPre
              let hInitRequires :=
                mkAppN (tc ``initRequires_of)
                  #[w, entryExpr, rootTy, dataInst, finalContracts, initPre, surjProof, hInitReqFn,
                    hInitPre]
              let hStepRequires :=
                mkAppN (tc ``stepRequires_of)
                  #[w, entryExpr, rootTy, dataInst, finalContracts, invConst, stepPre, hStepReqFn,
                    hStepPre]
              let hInitEstablishes ←
                if !initDecl.effectful then
                  do
                    let (hSpec, hEns) ←
                      buildPureReactorEns rootTy dataInst entryExpr finalContracts w
                          ``Link.ProgramEntry.init initDecl hInitContract initPre
                    let pTy := mkApp2 (tc ``Prod [.zero, .zero]) (tc ``Unit) rootTy
                    let hUserTarget ←
                      withLocalDeclD `__mp_r rootTy fun r => do
                          withLocalDeclD `__mp_p pTy fun p => do
                              withLocalDeclD `__mp_heq
                                  (←
                                    mkEq (mkApp (tc initDecl.name) r) (← mkAppM ``Option.some #[p]))
                                  fun heq => do
                                  let rhs :=
                                    mkApp invConst
                                      (←
                                        mkAppOptM ``Prod.snd
                                            #[some (tc ``Unit), some rootTy, some p])
                                  mkForallFVars #[r, p, heq] rhs
                    let hUser ←
                      match bound.get? `initEstablishes with
                      | some v =>
                        mkAppM ``Eq.mp #[← kernelEqRefl (← inferType v) hUserTarget, v]
                      | none =>
                        withLocalDeclD `__mp_r rootTy fun r => do
                            withLocalDeclD `__mp_p pTy fun p => do
                                withLocalDeclD `__mp_heq
                                    (←
                                      mkEq (mkApp (tc initDecl.name) r)
                                          (← mkAppM ``Option.some #[p]))
                                    fun heq => do
                                    let rhs ← mkLambdaFVars #[r, p, heq] (tc ``True.intro)
                                    mkAppM ``Eq.mp
                                        #[← kernelEqRefl (← inferType rhs) hUserTarget, rhs]
                    pure <|
                        mkAppN (tc ``initEstablishes_pure)
                          #[w, exits, entryExpr, rootTy, dataInst, finalContracts, invConst,
                            initPre, tc initDecl.name, surjProof, hInitPre, hSpec, hEns, hUser]
                else
                  do
                    let hEns ←
                      buildEffectReactorEns rootTy dataInst entryExpr finalContracts w
                          ``Link.ProgramEntry.init initDecl hInitContract
                    let hUser ←
                      match bound.get? `initEstablishes with
                      | some v =>
                        pure v
                      | none =>
                        withLocalDeclD `__mp_r rootTy fun r =>
                            withLocalDeclD `__mp_r' rootTy fun r' =>
                              withLocalDeclD `__mp_world (tc ``Millipede.World) fun world =>
                                withLocalDeclD `__mp_ev
                                  (mkApp (tc ``List [.zero]) (tc ``Millipede.Event)) fun ev =>
                                  withLocalDeclD `__mp_hp (mkApp initPre r) fun hp =>
                                    withLocalDeclD `__mp_post
                                      (mkAppN (tc (initDecl.name ++ `Post))
                                        #[r, tc ``Unit.unit, r', world, ev, w])
                                      fun hpost => do
                                      let hCont ←
                                        mkEq
                                            (←
                                              mkAppM ``Prod.snd
                                                  #[mkApp2 (tc ``Link.Reactor.cutAtExit) exits ev])
                                            (tc ``Bool.false)
                                      withLocalDeclD `__mp_hc hCont fun hc => do
                                          let rhs ←
                                            mkLambdaFVars #[r, r', world, ev, hp, hpost, hc]
                                                (tc ``True.intro)
                                          let tgt ←
                                            withLocalDeclD `__mp_ra rootTy fun ra => do
                                                withLocalDeclD `__mp_ra' rootTy fun ra' => do
                                                    withLocalDeclD `__mp_wa (tc ``Millipede.World)
                                                        fun wa => do
                                                        withLocalDeclD `__mp_ea
                                                            (mkApp (tc ``List [.zero])
                                                              (tc ``Millipede.Event))
                                                            fun ea => do
                                                            mkForallFVars #[ra, ra', wa, ea]
                                                                (fnArrow (mkApp initPre ra)
                                                                  (fnArrow
                                                                    (mkAppN
                                                                      (tc (initDecl.name ++ `Post))
                                                                      #[ra, tc ``Unit.unit, ra', wa,
                                                                        ea, w])
                                                                    (fnArrow
                                                                      (←
                                                                        mkEq
                                                                            (←
                                                                              mkAppM ``Prod.snd
                                                                                  #[mkApp2
                                                                                      (tc
                                                                                        ``Link.Reactor.cutAtExit)
                                                                                      exits ea])
                                                                            (tc ``Bool.false))
                                                                      (mkApp invConst ra'))))
                                          mkAppM ``Eq.mp
                                              #[← kernelEqRefl (← inferType rhs) tgt, rhs]
                    pure <|
                        mkAppN (tc ``initEstablishes_effect)
                          #[w, exits, entryExpr, rootTy, dataInst, finalContracts, invConst,
                            initPre, tc (initDecl.name ++ `Post), surjProof, hInitPre, hEns, hUser]
              let hStepPreserves ←
                if !stepDecl.effectful then
                  do
                    let (hSpec, hEns) ←
                      buildPureReactorEns rootTy dataInst entryExpr finalContracts w
                          ``Link.ProgramEntry.step stepDecl hStepContract stepPre
                    let pTy := mkApp2 (tc ``Prod [.zero, .zero]) (tc ``Unit) rootTy
                    let hUserTarget ←
                      withLocalDeclD `__mp_r rootTy fun r => do
                          withLocalDeclD `__mp_p pTy fun p => do
                              withLocalDeclD `__mp_hinv (mkApp invConst r) fun hinv => do
                                  withLocalDeclD `__mp_heq
                                      (←
                                        mkEq (mkApp (tc stepDecl.name) r)
                                            (← mkAppM ``Option.some #[p]))
                                      fun heq => do
                                      let rhs :=
                                        mkApp invConst
                                          (←
                                            mkAppOptM ``Prod.snd
                                                #[some (tc ``Unit), some rootTy, some p])
                                      mkForallFVars #[r, p, hinv, heq] rhs
                    let hUser ←
                      match bound.get? `stepPreserves with
                      | some v =>
                        mkAppM ``Eq.mp #[← kernelEqRefl (← inferType v) hUserTarget, v]
                      | none =>
                        withLocalDeclD `__mp_r rootTy fun r => do
                            withLocalDeclD `__mp_p pTy fun p => do
                                withLocalDeclD `__mp_hinv (mkApp invConst r) fun hinv => do
                                    withLocalDeclD `__mp_heq
                                        (←
                                          mkEq (mkApp (tc stepDecl.name) r)
                                              (← mkAppM ``Option.some #[p]))
                                        fun heq => do
                                        let rhs ← mkLambdaFVars #[r, p, hinv, heq] (tc ``True.intro)
                                        mkAppM ``Eq.mp
                                            #[← kernelEqRefl (← inferType rhs) hUserTarget, rhs]
                    pure <|
                        mkAppN (tc ``stepPreserves_pure)
                          #[w, exits, entryExpr, rootTy, dataInst, finalContracts, invConst,
                            stepPre, tc stepDecl.name, hStepPre, hSpec, hEns, hUser]
                else
                  do
                    let hEns ←
                      buildEffectReactorEns rootTy dataInst entryExpr finalContracts w
                          ``Link.ProgramEntry.step stepDecl hStepContract
                    let hUser ←
                      match bound.get? `stepPreserves with
                      | some v =>
                        pure v
                      | none =>
                        withLocalDeclD `__mp_r rootTy fun r =>
                            withLocalDeclD `__mp_r' rootTy fun r' =>
                              withLocalDeclD `__mp_world (tc ``Millipede.World) fun world =>
                                withLocalDeclD `__mp_ev
                                  (mkApp (tc ``List [.zero]) (tc ``Millipede.Event)) fun ev =>
                                  withLocalDeclD `__mp_hi (mkApp invConst r) fun hi =>
                                    withLocalDeclD `__mp_post
                                      (mkAppN (tc (stepDecl.name ++ `Post))
                                        #[r, tc ``Unit.unit, r', world, ev, w])
                                      fun hpost => do
                                      let hCont ←
                                        mkEq
                                            (←
                                              mkAppM ``Prod.snd
                                                  #[mkApp2 (tc ``Link.Reactor.cutAtExit) exits ev])
                                            (tc ``Bool.false)
                                      withLocalDeclD `__mp_hc hCont fun hc => do
                                          let rhs ←
                                            mkLambdaFVars #[r, r', world, ev, hi, hpost, hc]
                                                (tc ``True.intro)
                                          let tgt ←
                                            withLocalDeclD `__mp_ra rootTy fun ra => do
                                                withLocalDeclD `__mp_ra' rootTy fun ra' => do
                                                    withLocalDeclD `__mp_wa (tc ``Millipede.World)
                                                        fun wa => do
                                                        withLocalDeclD `__mp_ea
                                                            (mkApp (tc ``List [.zero])
                                                              (tc ``Millipede.Event))
                                                            fun ea => do
                                                            mkForallFVars #[ra, ra', wa, ea]
                                                                (fnArrow (mkApp invConst ra)
                                                                  (fnArrow
                                                                    (mkAppN
                                                                      (tc (stepDecl.name ++ `Post))
                                                                      #[ra, tc ``Unit.unit, ra', wa,
                                                                        ea, w])
                                                                    (fnArrow
                                                                      (←
                                                                        mkEq
                                                                            (←
                                                                              mkAppM ``Prod.snd
                                                                                  #[mkApp2
                                                                                      (tc
                                                                                        ``Link.Reactor.cutAtExit)
                                                                                      exits ea])
                                                                            (tc ``Bool.false))
                                                                      (mkApp invConst ra'))))
                                          mkAppM ``Eq.mp
                                              #[← kernelEqRefl (← inferType rhs) tgt, rhs]
                    pure <|
                        mkAppN (tc ``stepPreserves_effect)
                          #[w, exits, entryExpr, rootTy, dataInst, finalContracts, invConst,
                            stepPre, tc (stepDecl.name ++ `Post), hStepPre, hEns, hUser]
              let body :=
                mkAppN (tc `Millipede.Link.SourceObligations.mk)
                  #[tcVar, mkApp (tc meaningName) w, entryExpr, tc progSpecsName, hFunctions,
                    hInitSpec, hStepSpec, hInitRequires, hInitEstablishes, hStepRequires,
                    hStepPreserves]
              let concl :=
                mkApp4 (tc `Millipede.Link.SourceObligations) tcVar (mkApp (tc meaningName) w)
                  entryExpr (tc progSpecsName)
              let ty ← mkForallFVars (#[tcVar] ++ fvars) concl
              let val ← mkLambdaFVars (#[tcVar] ++ fvars) body
              return (ty, val)
      addPublicTheorem obName obProof.1 obProof.2

/-- Attempt `buildProgramBridge` automatically during `mp program`, rolling back all state if any
unit bridge or obligation is missing or unsupported. -/
def tryBuildProgramBridge (name : Name) : CommandElabM Unit := do
  let savedCmd ← get
  let savedTerm ← liftTermElabM saveState
  try
    modify fun s => { s with messages := {} }
    buildProgramBridge name
    let ok := !(← get).messages.hasErrors
    modify fun s => { s with messages := savedCmd.messages }
    unless ok do
      liftTermElabM (restoreState savedTerm)
      set savedCmd
  catch _ =>
    liftTermElabM (restoreState savedTerm)
    set savedCmd

@[command_elab mpObligations]
def elabMpObligations : CommandElab := fun stx => do
  requireModule stx "mp obligations"
  let
    `(
mp obligations $id:ident) :=
    stx | throwUnsupportedSyntax
  let name ← liftCoreM (realizeGlobalConstNoOverload id)
  buildProgramBridge name

@[command_elab mpProgram]
def elabMpProgram : CommandElab := fun stx =>
  failClosed do
    requireModule stx "mp program"
    liftCoreM (refuseTacticBlocks stx "mp program")
    let
      `(
mp program $id:ident$[$unitsClause:mpUnits]?($_:ident : $rootStx) init $initId:ident step
$stepId:ident$[$traceClause:mpTrace]? invariant $inv) :=
      stx
      | throwUnsupportedSyntax
    let name := (← getCurrNamespace) ++ id.getId
    refuseTaken
        [name, name ++ `Invariant, name ++ `InitEstablishes, name ++ `StepPreserves,
          name ++ `Assumed, name ++ `TraceInvariant, name ++ `TraceObligations]
        m!"the names of the program `{name}` and of its invariant's statements"
    let listed : Array Ident :=
      (unitsClause.map fun
            | `(mpUnits| units [$modules,*]) => modules.getElems
            | _ => #[]).getD
        #[]
    let root ←
      liftTermElabM <|
          withSealedBodies do
            let go : CheckM MTy := checkType rootStx
            go.run' 0
    let init ← reactorFn initId root
    let step ← reactorFn stepId root
    -- the listed modules, which must be imported, then the current module
    let env ← getEnv
    let mut linked : List Name := []
    for unitId in listed do
      let moduleName := unitId.getId
      unless env.getModuleIdx? moduleName |>.isSome do
        throwErrorAt unitId "`{moduleName}` is not an imported module"
      linked := linked ++ [moduleName]
    let units := linked ++ [env.mainModule]
    checkExternAgreement env stx units
    let entry : Link.ProgramEntry :=
      { name := toString name, root := root.core, init := init.sym, step := step.sym }
    -- the invariant, which `init` establishes and `step` preserves, over normal forms, made before
    -- the program is recorded
    let rootTy ← liftTermElabM root.lean
    elabGenerated
        (←
          `(
public def $(rootIdent (name ++ `Invariant)) : $rootTy → Prop :=
$inv))
        [name ++ `Invariant]
    checkGenerated (name ++ `Invariant) #[] inv (← `($rootTy → Prop))
    if !init.effectful && !step.effectful then
      let invId := mkCIdent (name ++ `Invariant)
      let establishes ←
        `(∀ (r : $rootTy) (r' : Unit × $rootTy), $(mkCIdent init.name) r = some r' → $invId r'.2)
      elabGenerated
          (←
            `(
public def $(rootIdent (name ++ `InitEstablishes)) : Prop :=
$establishes))
          [name ++ `InitEstablishes]
      checkGenerated (name ++ `InitEstablishes) #[] establishes (← `(Prop))
      let preserves ←
        `(∀ (r : $rootTy) (r' : Unit × $rootTy),
              $invId r → $(mkCIdent step.name) r = some r' → $invId r'.2)
      elabGenerated
          (←
            `(
public def $(rootIdent (name ++ `StepPreserves)) : Prop :=
$preserves))
          [name ++ `StepPreserves]
      checkGenerated (name ++ `StepPreserves) #[] preserves (← `(Prop))
    -- the relation of the root's guards, which every step keeps
    programRelation name root rootTy step
    let contracts := externContracts (← getEnv) (init.effects ++ step.effects)
    defineAssumed name contracts
    if let some clause := traceClause then
      let `(mpTrace| trace $traceInv) := clause | throwUnsupportedSyntax
      defineTraceObligations name rootTy traceInv init step
    let externContracts ← contracts.mapM ledgerContract
    liftTermElabM do
        addMpDef name (mkConst ``Link.ProgramEntry) (toExpr entry) (expose := true)
    modifyEnv fun env =>
        programExt.addEntry env
          (name,
            { entry, units, externContracts, root, initName := init.name, stepName := step.name })
    tryBuildProgramBridge name

/-- The compiled unit of a module, for a link: its interface and its object. The current module's
unit is the one `mp unit` published or a fresh compile. -/
def linkedUnit (ref : Syntax) (toolchain : Toolchain) (moduleName : Name) :
    CommandElabM (CompiledUnit × List Name × List String) := do
  let env ← getEnv
  if moduleName == env.mainModule then
    return (← currentUnit ref toolchain, unprovedFns env, privateSymbols env)
  match findUnit? env moduleName toolchain.name with
  | none =>
    if (findUnit? env moduleName).isSome then
      throwErrorAt ref "`{moduleName}` was not compiled for {toolchain.name}, and a unit is not \
        linked with another target's; its file lists {toolchain.name} in `mp.targets`"
    else
      throwErrorAt ref "`{moduleName}` publishes no unit; it ends with `mp unit`"
  | some { object := none, .. } =>
    throwErrorAt ref "the object of `{moduleName}` is not visible; the link reads it in a file \
      that only links, which is not a module"
  |
  some
      { interface, unproved, object := some object, generics, genericCalls, instances, cImports,
        imports, privateSyms, .. } =>
    return ({ interface, object, generics, genericCalls, instances, cImports, imports }, unproved,
        privateSyms)

/-- Refuse a link in which a unit imports a private function of another unit, which no compile
makes, since an importer sees no declaration of a private function: each private function's
symbol is global in the unit's object, under a name private to its module, and the link resolves
an import by name. -/
def checkPrivateImports (ref : Syntax) (linked : List (CompiledUnit × List String)) :
    CommandElabM Unit := do
  for (unit, _) in linked do
    for sym in unit.object.symbols do
      if sym.def?.isNone then
        if let some _ :=
            linked.find? fun (other, hidden) =>
              other.interface.name != unit.interface.name && hidden.contains sym.name then
          throwErrorAt ref "the program is refused: `{unit.interface.name}` imports `{sym.name}`, \
            a private function of another module"

@[command_elab mpBuild] def elabMpBuild : CommandElab := fun stx => do
  let `(mp build $id:ident $pathLit:str $[$objs:mpCObjects]? $[$allowUnproved:mpUnproved]?
      $[$target:mpTarget]?) := stx
    | throwUnsupportedSyntax
  let path := pathLit.getString
  let name ← liftCoreM (realizeGlobalConstNoOverload id)
  let some declared := (programExt.getState (← getEnv)).find? name
    | throwErrorAt id "`{name}` is not a Millipede program"
  let targetName := (target.map fun
    | `(mpTarget| target $name:str) => name.getString
    | _ => "").getD defaultTarget
  let some toolchain := toolchainNamed? targetName
    | throwErrorAt stx "`{targetName}` is not a target; the targets are {toolchains.map (·.name)}"
  let linked ← declared.units.mapM (linkedUnit stx toolchain)
  let unproved := linked.flatMap (·.2.1)
  checkPrivateImports stx (linked.map fun (unit, _, hidden) => (unit, hidden))
  unless unproved.isEmpty || allowUnproved.isSome do
    throwErrorAt stx "the theorems of {unproved} are not all proved, so the program is not built; \
      `mp build p \"path\" unproved` builds an executable that no theorem covers"
  -- a C object is a unit that declares nothing
  let cPaths : Array String := (objs.map fun
    | `(mpCObjects| c [$paths,*]) => paths.getElems.map (·.getString)
    | _ => #[]).getD #[]
  let cUnits ← cPaths.toList.mapM fun (cPath : String) => do
    let object ← Emit.readObjectFile ⟨cPath⟩
    return ({ object, interface := { name := cPath, exports := [] } } : CompiledUnit)
  -- the instances the units call, each compiled once after the unit that defines it
  let units ← match Driver.withInstances toolchain (cUnits ++ linked.map (·.1)) with
    | .ok units => pure units
    | .error msg => throwErrorAt stx "the program is refused: {msg}"
  match Link.linkUnitsFast toolchain units declared.entry with
  | .error msg => throwErrorAt stx "the program is refused: {msg}"
  | .ok built =>
    Emit.writeExecutableFile path (ByteArray.mk built.executable.toArray)
    let ledger := built.ledger toolchain units declared.entry
    IO.FS.writeFile (path ++ ".ledger")
      { ledger with executable := path, externContracts := declared.externContracts }.render
    let given : List String := (cUnits ++ linked.map (·.1)).map (·.interface.name)
    let instanceUnits := units.filter fun unit => !given.contains unit.interface.name
    for (unit, i) in instanceUnits.zipIdx do
      Emit.writeObjectFile (path ++ s!".inst{i}.o") unit.object
    if let some entry := built.objects.getLast? then
      Emit.writeObjectFile (path ++ ".entry.o") entry

end Millipede.Meta
