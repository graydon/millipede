module

import Millipede.Compile.LowerSimPlace
import Millipede.Compile.LowerSimLet
public import Millipede.Compile.LowerSimSwitch

/-!
# The simulation of a `match` on an enum

`matchEnum_sim` proves that a `match` on an enum simulates when its arms do. Its code resolves
the scrutinee's place by `resolvePlace_found`, loads the tag word from the start of the enum's
bytes, and runs the chain of tests that `lowerArms` writes, one per arm but the last, which
`arms_ends` follows to the arm of the tag. That arm binds a copy of the payload, which
`Inv.enumAt` finds at the payload's offset in the enum's bytes, in a new home as a `let` binds its
value, by `letHome` and `Inv.push`, and `LetBound.body` drops it again after the arm's body.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## The enum's bytes -/

/-- An enum value at a path's home holds its tag in the first word and its payload, encoded as
its constructor's payload type, at the payload's offset, inside the home's readable bytes. -/
private theorem Inv.enumAt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path} {home : PathHome}
    {payloads : TyList} {lin : Bool} {tag : Nat} {payload : Val}
    (hh : homeIn run scope path = some home) (hty : home.ty = .enum payloads lin)
    (get : st.get path = some (.enum tag payload)) :
    tag < 2 ^ width.bits ∧
      width.bytes ≤ home.ty.size width ∧
        fst.mem.readBytes home.addr width.bytes = Memory.natBytes tag width.bytes ∧
          ∃ pty pb,
            payloads.get? tag = some pty ∧
              Ty.encodeIn width (homeIn run scope) pty payload = some pb ∧
                Layout.payloadOffset width (payloads.shapes width) + pb.length ≤
                    home.ty.size width ∧
                  let at_ := home.addr + Layout.payloadOffset width (payloads.shapes width)
                  fst.mem.readBytes at_ pb.length = pb ∧ fst.mem.readable at_ pb.length = true := by
  obtain ⟨fits, v, get', bytes, enc, read⟩ := inv.pathValue hh
  rw [get, Option.some.injEq] at get'; subst get'
  have len := Ty.encodeIn_length width _ _ _ _ enc; have readable := inv.homeReadable hh
  simp only [hty] at enc len fits readable; simp only [Ty.encodeIn] at enc
  split at enc; case isFalse => simp at enc
  next small =>
    obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.1 enc
    obtain ⟨pty, hget, penc⟩ := Option.bind_eq_some_iff.1 ((encodeAtIn_eq _ _ _).symm.trans hpb)
    have off := Layout.roundUp_ge width.bytes _ (Layout.maxAlign_pos (payloads.shapes width))
    simp only [Layout.enumBytes, Layout.payloadOffset, List.length_append, Memory.natBytes_length,
      Layout.zeros_length] at len off read
    have tagRead :=
      readBytes_part (pre := []) (part := Memory.natBytes tag width.bytes) (post :=
        Layout.zeros (Layout.payloadOffset width (payloads.shapes width) - width.bytes) ++ pb ++
          Layout.zeros
            ((Layout.enumShape width (payloads.shapes width)).size -
              Layout.payloadOffset width (payloads.shapes width) -
              pb.length))
        (by simpa [List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read)
    have payRead :=
      readBytes_part (pre :=
        Memory.natBytes tag width.bytes ++
          Layout.zeros (Layout.payloadOffset width (payloads.shapes width) - width.bytes))
        (part := pb) (post :=
        Layout.zeros
          ((Layout.enumShape width (payloads.shapes width)).size -
            Layout.payloadOffset width (payloads.shapes width) -
            pb.length))
        (by simpa [List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read)
    simp only [List.length_append, Memory.natBytes_length, Layout.zeros_length, List.length_nil,
      Nat.add_zero] at tagRead payRead
    refine
      ⟨small, by
        rw [hty]; omega, by simpa using tagRead, pty, pb, hget, penc, by
        rw [hty]; simp only [Layout.payloadOffset]; omega, ?_, ?_⟩
    · simpa [Layout.payloadOffset,
        show
            width.bytes +
                (Layout.roundUp width.bytes (Layout.maxAlign (payloads.shapes width)) -
                  width.bytes) =
              Layout.roundUp width.bytes (Layout.maxAlign (payloads.shapes width))
            by omega] using
        payRead
    · simpa [Nat.add_sub_cancel' (Nat.le_refl _), Layout.payloadOffset, Nat.add_comm] using
        readable_within readable (start :=
          Layout.roundUp width.bytes (Layout.maxAlign (payloads.shapes width))) (len := pb.length)
          (by omega)

/-! ## The chain of tests -/

/-- Arm `k` of a list that Core runs is there. -/
public theorem evalArm_some {ctx : Core.Ctx} :
    ∀ {arms : ExpList} {k : Nat} {st : State} {out : Outcome},
      arms.evalArm ctx k st = some out → ∃ arm, armAt arms k = some arm ∧ arm.eval ctx st = some out
  | .nil, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons _ _, 0, _, _, h => ⟨_, rfl, h⟩
  | .cons _ rest, k + 1, _, _, h => evalArm_some (arms := rest) (k := k) h

/-- Each arm of a `match` on an enum has, in the context with its payload, a type that is the
arms' whenever it is some type. -/
public theorem armsTy_at {ctx : Check.Ctx} :
    ∀ {payloads : TyList} {arms : ExpList} {ty : Option Ty} {k : Nat} {arm : Exp} {pty : Ty},
      Check.armsTy ctx payloads arms = .ok ty →
        armAt arms k = some arm →
        payloads.get? k = some pty →
        ∃ tk, Check.typeOf (ctx.push pty .payload) arm = .ok tk ∧ ∀ t, tk = some t → ty = some t
  | .cons t ts, .cons a rest, ty, k, arm, pty, h, at_, hk => by
    cases k with
    | zero =>
      simp only [armAt, TyList.get?, Option.some.injEq] at at_ hk; subst at_ hk
      cases ts <;> cases rest <;> simp only [Check.armsTy, except_bind_ok] at h
      all_goals
        first
        | exact ⟨ty, h, fun _ h => h⟩
        | (obtain ⟨ta, ha, _, -, joined⟩ := h; exact ⟨ta, ha, (join_some joined).1⟩)
    | succ k =>
      cases rest with
      | nil => simp [armAt] at at_
      | cons a'
        rest =>
        obtain ⟨_, -, tr, hr, joined⟩ := by simpa only [Check.armsTy, except_bind_ok] using h
        obtain ⟨tk, typed, same⟩ :=
          armsTy_at hr (by simpa [armAt] using at_) (by simpa [TyList.get?] using hk)
        exact ⟨tk, typed, fun t ht => (join_some joined).2 t (same t ht)⟩
  | .nil, _, _, _, _, _, _, _, hk => by simp [TyList.get?] at hk
  | .cons _ _, .nil, _, _, _, _, _, at_, _ => by simp [armAt] at at_

/-- Each arm of a `match` on an enum passes the borrow checker, in the context with its payload,
when the arms do. -/
private theorem borrowArms_at {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {pty : Ty}
      {r : List Borrow.Target},
      Borrow.borrowArms ctx loans live payloads arms = .ok r →
        armAt arms k = some arm →
        payloads.get? k = some pty →
        ∃ r', Borrow.borrowExp (ctx.push pty .payload) loans live arm = .ok r'
  | .cons t ts, .cons a rest, k, arm, pty, r, h, at_, hk => by
    obtain ⟨ra, ha, -, -, rr, hr, -⟩ := by simpa only [Borrow.borrowArms, except_bind_ok] using h
    cases k with
    | zero =>
      simp only [armAt, TyList.get?, Option.some.injEq] at at_ hk; subst at_ hk; exact ⟨ra, ha⟩
    | succ k => exact borrowArms_at hr at_ hk
  | .nil, _, _, _, _, _, _, _, hk => by simp [TyList.get?] at hk
  | .cons _ _, .nil, _, _, _, _, _, at_, _ => by simp [armAt] at at_

variable {w : Nat} {ctx : Flat.Ctx w}

/-- The chain of tests that `lowerArms` writes from constructor `k` on runs the arm of the tag
`n`, as the chain of that one arm, from a state that differs from the chain's first only in
temporaries. -/
private theorem arms_ends {scope : Scope} {payloads : TyList} {op : Flat.Operand} {payload : Src}
    {dest : Dest} {G : Flat.Outcome w → Prop} {n : Nat} :
    ∀ (arms : ExpList) (k : Nat) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State w),
      lowerArms scope payloads arms k op payload dest m = .ok (code, m') →
        ChainReady m fst op [] n →
        k ≤ n →
        (armAt arms (n - k)).isSome →
        (∀ arm m₀ m₀' armCode,
          armAt arms (n - k) = some arm →
            lowerArms scope payloads (.cons arm .nil) n op payload dest m₀ = .ok (armCode, m₀') →
            Alloc.Grows m m₀ →
            Alloc.Grows m₀' m' →
            ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx armCode fst' o ∧ G o) →
        ∃ o, Ends ctx code fst o ∧ G o
  | .nil, _, _, _, _, _, lowered, _, _, _, _ => by simp [lowerArms] at lowered
  | .cons arm rest, k, m, m', code, fst, lowered, ready, le, hsome, armOk => by
    have ih :=
      arms_ends (G := G) (n := n) (scope := scope) (payloads := payloads) (op := op) (payload :=
        payload) (dest := dest) rest (k + 1)
    have whole := lowered
    cases hk : payloads.get? k with
    | none => simp [lowerArms, hk, M.bind_ok] at lowered
    | some pty =>
      simp only [lowerArms, hk, M.bind_ok, M.pure_ok] at lowered
      obtain ⟨_, _, ⟨rfl, rfl⟩, armCode, a₁, armLow, rest'⟩ := lowered
      cases rest with
      | nil =>
        obtain rfl : n = k := by
          cases h : n - k <;> simp only [h, armAt, Option.isSome_none, Bool.false_eq_true] at hsome;
          omega
        exact
          armOk arm m m' code (by simp [armAt]) whole (Alloc.Grows.refl _) (Alloc.Grows.refl _) fst
            (OnlyFresh.refl _ _)
      | cons arm' rest =>
        simp only [testEq, M.bind_ok, freshSlot_ok, M.pure_ok] at rest'
        obtain
          ⟨⟨tc, test⟩, a₂, ⟨t, a₃, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, others, a₄, othersOk, rfl, rfl⟩ :=
          rest'
        have single :
          lowerArms scope payloads (.cons arm .nil) k op payload dest m = .ok (armCode, a₁) := by
          simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow
        have gArm := lowerArms_grows _ _ _ _ _ _ _ _ _ _ single
        have gOthers := lowerArms_grows _ _ _ _ _ _ _ _ _ _ othersOk
        have grows₁ : Alloc.Grows m { a₁ with nextSlot := a₁.nextSlot + 1 } :=
          gArm.trans (Alloc.Grows.bump a₁ 1)
        refine
          ready.test gArm.slots
            (by
              have := ready.small; omega)
            fun fst₁ fresh₁ word => ?_
        by_cases same : n = k
        · subst same
          simpa using
            armOk arm m a₁ armCode (by simp [armAt]) single (Alloc.Grows.refl _)
              ((Alloc.Grows.bump a₁ 1).trans gOthers) fst₁ fresh₁
        simpa [same] using
          ih _ _ others fst₁ othersOk
            ⟨ready.w_pos, word, fun j h => Nat.lt_of_lt_of_le (ready.below j h) grows₁.slots,
              ready.small, by simp⟩
            (by omega)
            (by
              rw [show n - k = n - (k + 1) + 1 by omega] at hsome; simpa [armAt] using hsome)
            (fun arm₀ m₀ m₀' code' at_ low g₀ g₁ fst' fresh =>
              armOk arm₀ m₀ m₀' code'
                (by
                  rw [show n - k = n - (k + 1) + 1 by omega]; simpa [armAt] using at_)
                low (grows₁.trans g₀) g₁ fst' (fresh₁.trans (fresh.mono grows₁.slots)))

/-! ## The `match` -/

/-- A `match` on an enum simulates when its arms do. The scrutinee's code leaves the address of
its home, from which the tag is loaded; `arms_ends` follows the chain of tests to the arm of the
tag, which copies the payload from its offset into a new home as a `let` binds its value, binds it
by `Inv.push`, runs the arm's body, and drops the payload by `LetBound.body`. -/
public theorem matchEnum_sim (width : Width) {scrut : Core.Place} {arms : ExpList}
    (simArms : ArmsSim width arms) : ExpSim width (.matchEnum scrut arms) := by
  intro run low chk st fst out before eval
  have sw := before.inv.scopeWidth
  obtain ⟨r, m₁, rOk, rest⟩ := by simpa only [lowerExp_matchEnum, M.bind_ok] using before.lowered
  obtain ⟨t, typedP, armsTyOk⟩ := by simpa only [Check.typeOf, except_bind_ok] using before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  obtain ⟨_, -, t', typedP', borrowedArms⟩ := by
    simpa only [Borrow.borrowExp, except_bind_ok] using borrowed
  rw [typedP', Except.ok.injEq] at typedP; subst typedP
  have soundAll := before.sound; rw [Borrow.NoAlias.visits.eq_def] at soundAll
  have evalMatch := eval; simp only [Exp.eval, before.inv.runOk.coreWidth] at eval soundAll
  cases hres : scrut.resolve width st with
  | none => simp [hres] at eval
  | some path =>
    cases hget : st.get path with
    | none => simp [hres, hget] at eval
    | some v =>
      cases v <;> simp only [hres, hget, reduceCtorEq, Option.map_eq_some_iff] at eval
      rename_i tag payload; obtain ⟨outArm, evalArms, rfl⟩ := eval
      simp only [hres, hget] at soundAll
      obtain ⟨arm, hat, evalA⟩ := evalArm_some evalArms; have at_ := armAt_some hat
      have invT := before.inv.tick
      obtain ⟨rfl, ⟨fst₁, found⟩, -⟩ :=
        before.placeFound rOk typedP' (by rwa [before.inv.runOk.coreWidth])
      have g₁ := grows_resolvePlace _ _ _ _ _ rOk; rcases r with ⟨code, loc, rty⟩
      simp only at rest found armsTyOk borrowedArms
      cases rty with
      | enum payloads lin =>
        cases loc with
        | mem a
          o =>
          simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest armsTyOk borrowedArms
          obtain ⟨_, _, ⟨rfl, rfl⟩, tagW, _, tagOk, chain, _, chainOk, lowCode, rfl⟩ := rest
          obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk; rw [sw] at chainOk tagBytes
          obtain ⟨eh, hh, homeTy, addr, -, -⟩ := found.at_; simp only at homeTy addr
          obtain ⟨small, sizeGe, tagRead, pty, pb, hk, penc, payIn, payRead, payReadable⟩ :=
            invT.enumAt hh homeTy hget
          have fits := (invT.pathValue hh).1
          have sizeE := sizeGe; rw [homeTy] at payIn fits sizeE
          have addrEq :=
            addr
              (by
                rw [← homeTy]
                cases width.valid with
                | inl h => simp [Width.bytes, h] at sizeGe; omega
                | inr h => simp [Width.bytes, h] at sizeGe; omega)
          have aBelow : a < m₁.nextSlot := (found.below a (by simp [locSlots])).1
          have tagAt : effectiveAddr ((Flat.Operand.slot a).eval fst₁.frame) o = eh.addr := by
            rw [Operand.eval_slot, effectiveAddr_of_fits (size := width.bytes)
              (by
                cases width.valid with
                | inl h => simp [Width.bytes, h]
                | inr h => simp [Width.bytes, h])
              (by omega), addrEq]
          let fstL : Flat.State width.bits :=
            { fst₁ with
              frame :=
                fst₁.frame.set m₁.nextSlot
                  (BitVec.ofNat width.bits (fst₁.mem.readNat eh.addr tagW.bytes)) }
          have load : Reaches run.flat (.load m₁.nextSlot tagW (.slot a) o) fst₁ fstL :=
            Reaches.load (ctx := run.flat) (dst := m₁.nextSlot) (width := tagW) tagAt
              (by
                rw [tagBytes, found.fresh.mem];
                simpa using
                  readable_within (invT.homeReadable hh) (start := 0) (len := width.bytes)
                    (by omega))
          have tagWord :
            (Flat.Operand.slot m₁.nextSlot).eval fstL.frame =
              BitVec.ofNat width.bits tag := by
            simp only [fstL, Operand.eval_slot, Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat,
              tagBytes, found.fresh.mem]
            rw [tagRead, Layout.bytesToNat_natBytes, Width.pow_bytes, Nat.mod_eq_of_lt small]
          have freshL : OnlyFresh low.before { fst with cost := fst.cost + 1 } fstL :=
            found.fresh.trans
              (OnlyFresh.set (alloc := low.before) g₁.slots
                (BitVec.ofNat width.bits (fst₁.mem.readNat eh.addr tagW.bytes)))
          have gM : Alloc.Grows low.before { m₁ with nextSlot := m₁.nextSlot + 1 } :=
            g₁.trans (Alloc.Grows.bump _ 1)
          obtain ⟨o', ends, goal⟩ :=
            arms_ends (ctx := run.flat) (G := fun o =>
              Finish run low.scope low.before chk.ty low.dest fst outArm.pop o) arms 0 _ _ chain
              fstL chainOk
              { w_pos := by cases width.valid with | inl h => omega | inr h => omega
                word := tagWord, below := by simp, small := small,
                casesSmall := by simp }
              (Nat.zero_le _) (by simp [hat])
              (fun arm₀ m₀ m₀' armCode hat₀ lowA g₀ g₁' fst' freshT => by
                simp only [Nat.sub_zero, hat, Option.some.injEq] at hat₀; subst hat₀
                simp only [lowerArms_cons, hk, M.bind_ok, M.pure_ok] at lowA
                obtain ⟨_, _, ⟨rfl, rfl⟩, armCode', aW, withinOk, rfl, rfl⟩ := lowA
                obtain ⟨aIn, inner, rfl⟩ := withinScope_ok withinOk; simp only [M.bind_ok] at inner
                obtain
                  ⟨vhome, _, homeOk, ⟨hc, hd⟩, aHome, destOk, bind, aBind, bindOk, bodyCode, aBody,
                    bodyOk, pureOk⟩ :=
                  inner
                obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 pureOk
                let nv : Var := ⟨pty, vhome, false⟩; have gM₀ := gM.trans g₀
                have growsHome :=
                  (grows_homeFor _ _ _ _ _ _ homeOk).trans (grows_homeDest _ _ _ _ _ _ destOk)
                have growsBind := grows_copy _ _ _ _ _ _ _ bindOk;
                have growsBody := lowerExp_grows _ _ _ _ _ _ bodyOk
                have fitsAll : aBody.dataMax ≤ run.dataBytes := Nat.le_trans g₁'.size before.fits
                have freshA := freshL.trans (freshT.mono gM.slots)
                have invA := (freshA.inv invT).realloc (invT.allocated.grow gM₀)
                obtain ⟨fstH, reachH, freshH, home⟩ :=
                  letHome invA (nv := nv) (homeShape homeOk destOk)
                    (Nat.le_trans (growsBind.trans growsBody).size fitsAll)
                have readyH : StoreReady run low.scope aHome st.tick fstH pty hd :=
                  ⟨(freshH.inv invA).realloc (invA.allocated.grow growsHome), home.dest,
                    Nat.le_trans (growsBind.trans growsBody).size fitsAll⟩
                have aSame : fstH.frame.slots a = fst₁.frame.slots a := by
                  rw [freshH.slots a
                      (Nat.lt_of_lt_of_le (show a < m₁.nextSlot + 1 by omega) g₀.slots),
                    freshT.slots a (show a < m₁.nextSlot + 1 by omega)]
                  simp [fstL, Frame.set_slots, show a ≠ m₁.nextSlot by omega]
                have memH : fstH.mem = fst.mem := by rw [freshH.mem, freshA.mem]
                have srcAt :
                  (fstH.frame.slots a).toNat +
                      (o + Layout.payloadOffset width (payloads.shapes width)) =
                    eh.addr + Layout.payloadOffset width (payloads.shapes width) := by
                  rw [aSame, ← addrEq]; omega
                rw [sw] at bindOk
                obtain ⟨fstB, charged, le, reachB, stored⟩ :=
                  copy_stored (ctx := run.flat) (v := payload) (ty := pty) (src :=
                    .mem a (o + Layout.payloadOffset width (payloads.shapes width))) (dest := hd)
                    { grows := Nat.le_refl _, fits := home.dest.fits
                      holds :=
                        ⟨pb, penc, fun _ => by
                          rw [srcAt]; omega, by
                          rw [srcAt, memH]; exact payReadable, by
                          rw [srcAt, memH]; exact payRead⟩
                      srcBelow := fun n hn => by
                        simp only [srcSlots, List.mem_singleton] at hn; subst hn
                        exact
                          Nat.lt_of_lt_of_le
                            (Nat.lt_of_lt_of_le (show n < m₁.nextSlot + 1 by omega) g₀.slots)
                            growsHome.slots
                      destBelow := home.dest.reads,
                      room := fun b p h pos => by
                        subst h; exact DestOk.room readyH pos
                      pairApart := ⟨nofun, nofun, fun a₁ _ g ha hhd heq => by
                        cases ha; subst heq
                        have h1 := home.slotsAbove a (by simp [destSlots, hhd])
                        have h2 := g₀.slots
                        dsimp only at h2
                        omega⟩
                      memApart := fun t o'' b p hs hd' => by
                        cases hs; subst hd'; rw [srcAt];
                        have plen := Ty.encodeIn_length width _ _ _ _ penc
                        have :=
                          home.dest.freshApart hh (y :=
                            eh.addr + Layout.payloadOffset width (payloads.shapes width))
                            ⟨by omega, by
                              rw [homeTy]; simp only [nv]; omega⟩
                        simp only [nv] at this; omega }
                    bindOk
                have unitImp : pty = .unit → payload = .unit := fun h => by
                  subst h;
                  cases payload <;>
                    simp only [Ty.encodeIn, Option.some.injEq, reduceCtorEq] at penc;
                  rfl
                obtain ⟨keepsB, -, invB, holdsB⟩ := stored_finish readyH stored unitImp
                let fstR : Flat.State width.bits := { fstB with cost := fstB.cost + charged }
                have invR : Inv run low.scope low.before st.tick fstR :=
                  (invB.realloc before.inv.allocated).withCost
                    (by
                      simpa [stored.cost, freshH.cost, freshA.cost, freshT.cost, State.tick] using
                        charge_le before.inv.cost
                          (show charged ≤ run.work by
                            have := growsBody.work; have hw := g₁'.work; dsimp only at hw;
                            have := before.workFits; omega))
                have soundArm :
                  ∀ visit ∈ Borrow.NoAlias.visits run.core arm (st.tick.push payload),
                    VisitOk width run.core visit :=
                  fun visit mem =>
                  soundAll visit
                    (List.mem_cons_of_mem _
                      (by
                        rw [at_.visit]; exact mem))
                obtain ⟨tk, typedArm, same⟩ := armsTy_at armsTyOk hat hk;
                obtain ⟨_, borrowArm⟩ := borrowArms_at borrowedArms hat hk
                have noEscape :
                  ∀ v',
                    outArm.signal = .normal v' →
                      Borrow.NoAlias.pointsBelow (cellsOf run low.scope).length v' = true :=
                  fun v' sig => by
                  rw [← before.inv.cells.1]
                  exact
                    (before.sound _ (visits_self _ _ _)).2 v' outArm.state.pop
                      (by
                        rw [evalMatch]; simp [Outcome.pop, sig])
                have keepsR :=
                  (Keeps.tick.then (freshA.trans (freshH.mono gM₀.slots)).keeps).then
                    (Keeps.fromFresh keepsB (gM₀.trans growsHome)
                      (fun n hn => Nat.le_trans gM₀.slots (home.slotsAbove n hn))
                      (fun t cell ht hc s hs pos => by
                        cases ht; have := home.bytesAbove cell hc s hs pos; have := gM₀.top; omega))
                obtain ⟨fuelBody, fin⟩ :=
                  LetBound.body (after := aBody) (code := bodyCode) (fstB := fstR) (chkB :=
                    ⟨chk.ctx.push pty .payload, tk, chk.loans, chk.liveAfter⟩)
                    ⟨⟨keepsR.slots, keepsR.bytes⟩, before.inv.allocated,
                      (home.fresh aBind growsBind (Nat.le_trans growsBody.size fitsAll)).mono gM₀,
                      invR,
                      home.holds _ fstR payload (keepsB.reads home.dest) unitImp (holdsB _ · rfl)⟩
                    (at_.sim width simArms) soundArm
                    (fun inv dest =>
                      { lowered := bodyOk, fits := fitsAll,
                        workFits := Nat.le_trans g₁'.work before.workFits, typed := typedArm,
                        borrowed := ⟨_, borrowArm⟩, agrees := before.agrees.push pty vhome rfl,
                        callees :=
                          before.callees.mono
                            ⟨fun x m => by simpa [callSites] using at_.calls x m, fun x m => by
                              simpa [externSites] using at_.externs x m, fun x m => by
                              simpa [syscallSites] using at_.syscalls x m⟩,
                        inv, sound := soundArm, dest })
                    before.dest same noEscape evalA
                exact
                  ⟨_,
                    codeEq ▸
                      Ends.seqs_cons reachH (Ends.seqs_cons reachB ⟨fin.fueled, fuelBody, rfl⟩),
                    fin⟩)
          obtain ⟨-, fuel, exec⟩ : Ends run.flat low.code fst o' :=
            lowCode ▸
              Ends.seqs_cons (Reaches.tick fst 1)
                (Ends.seqs_cons found.reach (Ends.seqs_cons load ends))
          exact ⟨fuel, exec ▸ goal⟩
        | _ => exact (M.refuse_ok.1 rest).elim
      | _ => cases loc <;> exact (M.refuse_ok.1 rest).elim

/-- Decoded tag and payload byte layout of an enum held in memory under `Inv`. This is proof-only
evidence exposed for downstream lowering proofs. -/
public structure EnumAtInfo {width : Width} (run : Run width) (scope : Scope)
    (fst : Flat.State width.bits) (home : PathHome) (payloads : TyList) (tag : Nat)
    (payload : Val) (pty : Ty) (pb : List UInt8) : Prop where
  /-- the tag fits in a target word -/
  small : tag < 2 ^ width.bits
  /-- the enum occupies at least one target word -/
  sizeGe : width.bytes ≤ home.ty.size width
  /-- the tag bytes sit at the start of `home` -/
  tagRead : fst.mem.readBytes home.addr width.bytes = Memory.natBytes tag width.bytes
  /-- `payloads.get? tag = some pty` -/
  getTy : payloads.get? tag = some pty
  /-- `pb` is the encoding of `payload` at `pty` -/
  penc : Ty.encodeIn width (homeIn run scope) pty payload = some pb
  /-- the payload bytes lie within the enum's size -/
  payIn : Layout.payloadOffset width (payloads.shapes width) + pb.length ≤ home.ty.size width
  /-- memory at the payload offset reads back `pb` -/
  payRead : fst.mem.readBytes (home.addr + Layout.payloadOffset width (payloads.shapes width))
    pb.length = pb
  /-- memory at the payload offset is readable -/
  payRd : fst.mem.readable (home.addr + Layout.payloadOffset width (payloads.shapes width))
    pb.length = true

/-- Inputs specifying an enum value held at a Core path in a lowered state. This is data,
collecting the state, path, memory home, and enum value for `Inv.enumAtInfo`. -/
public structure EnumAtQuery {width : Width} (run : Run width) (scope : Scope) where
  /-- allocator state at the lookup point -/
  alloc : Alloc
  /-- Core state holding the enum -/
  st : State
  /-- Flat state matching `st` -/
  fst : Flat.State width.bits
  /-- Core path pointing to the enum -/
  path : Core.Path
  /-- lowered memory home of `path` -/
  home : PathHome
  /-- variant payload types of the enum -/
  payloads : TyList
  /-- linearity flag of the enum type -/
  lin : Bool
  /-- active variant tag -/
  tag : Nat
  /-- active variant payload value -/
  payload : Val

/-- Evidence that an `EnumAtQuery` refers to a valid enum stored under `Inv`. This is proof-only
evidence. -/
public structure EnumAtQuery.Ok {width : Width} {run : Run width} {scope : Scope}
    (q : EnumAtQuery run scope) : Prop where
  /-- the Flat state satisfies `Inv` for `q.st` -/
  inv : Inv run scope q.alloc q.st q.fst
  /-- `q.home` is the lowered memory home of `q.path` -/
  homeEq : homeIn run scope q.path = some q.home
  /-- the home has the enum type with payloads `q.payloads` -/
  tyEq : q.home.ty = .enum q.payloads q.lin
  /-- reading `q.path` in Core yields the enum with `q.tag` and `q.payload` -/
  getEq : q.st.get q.path = some (.enum q.tag q.payload)

/-- Reading an enum through `Inv` yields its tag and payload byte layout as `EnumAtInfo`. -/
public theorem Inv.enumAtInfo {width : Width} {run : Run width} {scope : Scope}
    (q : EnumAtQuery run scope) (hq : q.Ok) :
    ∃ pty pb, EnumAtInfo run scope q.fst q.home q.payloads q.tag q.payload pty pb := by
  have h := hq.inv.enumAt hq.homeEq hq.tyEq hq.getEq
  obtain ⟨pty, pb, hpay⟩ := h.2.2.2
  exact ⟨pty, pb, {
    small := h.1
    sizeGe := h.2.1
    tagRead := h.2.2.1
    getTy := hpay.1
    penc := hpay.2.1
    payIn := hpay.2.2.1
    payRead := hpay.2.2.2.1
    payRd := hpay.2.2.2.2
  }⟩

/-- Inputs locating one arm inside a borrow-checked enum match. This is data. -/
public structure BorrowArmQuery where
  /-- typing context outside the match -/
  ctx : Check.Ctx
  /-- active borrow loans -/
  loans : List Borrow.Loan
  /-- live variable levels after the match -/
  live : List Nat
  /-- payload types of the enum variants -/
  payloads : TyList
  /-- match arm expressions -/
  arms : ExpList
  /-- index of the selected arm -/
  idx : Nat
  /-- selected arm expression -/
  arm : Exp
  /-- payload type of the selected variant -/
  pty : Ty

/-- Borrow checking a list of match arms implies borrow checking the selected arm succeeds. -/
public theorem borrowArms_at_ok (q : BorrowArmQuery) {r : List Borrow.Target}
    (h : Borrow.borrowArms q.ctx q.loans q.live q.payloads q.arms = .ok r)
    (hat : armAt q.arms q.idx = some q.arm) (hpty : q.payloads.get? q.idx = some q.pty) :
    ∃ r', Borrow.borrowExp (q.ctx.push q.pty .payload) q.loans q.live q.arm = .ok r' :=
  borrowArms_at h hat hpty

end Millipede.Lower.Sim
