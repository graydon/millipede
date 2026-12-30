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
`Inv.enumAtInfo` finds at the payload's offset in the enum's bytes, in a new home as a `let`
binds its value, by `letHome` and `Inv.push`, and `LetBound.body` drops it again after the arm's
body.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## The enum's bytes -/

/-- Decoded tag and payload byte layout of an enum held in memory under `Inv`. This is proof-only
evidence exposed for downstream lowering proofs. -/
public structure EnumAtInfo {width : Width} (run : Run width) (scope : Scope)
    (fst : Flat.State width.bits) (home : PathHome) (payloads : TyList) (tag : Nat) (payload : Val)
    (pty : Ty) (payBytes : List UInt8) : Prop where
  /-- the tag fits in a target word -/
  small : tag < 2 ^ width.bits
  /-- the enum occupies at least one target word -/
  sizeGe : width.bytes ≤ home.ty.size width
  /-- the tag bytes sit at the start of `home` -/
  tagRead : fst.mem.readBytes home.addr width.bytes = Memory.natBytes tag width.bytes
  /-- `payloads.get? tag = some pty` -/
  getTy : payloads.get? tag = some pty
  /-- `payBytes` is the encoding of `payload` at `pty` -/
  penc : Ty.encodeIn width (homeIn run scope) pty payload = some payBytes
  /-- the payload bytes lie within the enum's size -/
  payIn : Layout.payloadOffset width (payloads.shapes width) + payBytes.length ≤ home.ty.size width
  /-- memory at the payload offset reads back `payBytes` -/
  payRead :
    fst.mem.readBytes (home.addr + Layout.payloadOffset width (payloads.shapes width))
        payBytes.length =
      payBytes
  /-- memory at the payload offset is readable -/
  payRd :
    fst.mem.readable (home.addr + Layout.payloadOffset width (payloads.shapes width))
        payBytes.length =
      true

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
    ∃ pty payBytes, EnumAtInfo run scope q.fst q.home q.payloads q.tag q.payload pty payBytes := by
  obtain ⟨v, bytes, pv⟩ :=
    Inv.pathValue_view (ctx := ⟨run, scope, q.alloc, q.st, q.fst⟩) hq.inv hq.homeEq
  have fits := pv.fits
  have get' := pv.get
  have enc := pv.enc
  have read := pv.read
  rw [hq.getEq, Option.some.injEq] at get'
  subst get'
  have len :=
    Ty.encodeIn_length width (homeIn run scope) q.home.ty (.enum q.tag q.payload) bytes enc
  have readable := hq.inv.homeReadable hq.homeEq
  simp only [hq.tyEq] at enc len fits readable
  simp only [Ty.encodeIn] at enc
  split at enc
  · next small =>
      obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.1 enc
      obtain ⟨pty, hget, penc⟩ := Option.bind_eq_some_iff.1 ((encodeAtIn_eq _ _ _).symm.trans hpb)
      have off := Layout.roundUp_ge width.bytes _ (Layout.maxAlign_pos (q.payloads.shapes width))
      simp only [Layout.enumBytes, Layout.payloadOffset, List.length_append, Memory.natBytes_length,
        Layout.zeros_length] at len off read
      have tagRead :=
        readBytes_part (pre := []) (part := Memory.natBytes q.tag width.bytes) (post :=
          Layout.zeros (Layout.payloadOffset width (q.payloads.shapes width) - width.bytes) ++ pb ++
            Layout.zeros
              ((Layout.enumShape width (q.payloads.shapes width)).size -
                Layout.payloadOffset width (q.payloads.shapes width) -
                pb.length))
          (by simpa [List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read)
      have payRead :=
        readBytes_part (pre :=
          Memory.natBytes q.tag width.bytes ++
            Layout.zeros (Layout.payloadOffset width (q.payloads.shapes width) - width.bytes))
          (part := pb) (post :=
          Layout.zeros
            ((Layout.enumShape width (q.payloads.shapes width)).size -
              Layout.payloadOffset width (q.payloads.shapes width) -
              pb.length))
          (by simpa [List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read)
      simp only [List.length_append, Memory.natBytes_length, Layout.zeros_length, List.length_nil,
        Nat.add_zero] at tagRead payRead
      refine ⟨pty, pb, small, ?_, by simpa using tagRead, hget, penc, ?_, ?_, ?_⟩
      · rw [hq.tyEq]
        omega
      · rw [hq.tyEq]
        simp only [Layout.payloadOffset]
        omega
      · simpa [Layout.payloadOffset,
          show
              width.bytes +
                  (Layout.roundUp width.bytes (Layout.maxAlign (q.payloads.shapes width)) -
                    width.bytes) =
                Layout.roundUp width.bytes (Layout.maxAlign (q.payloads.shapes width))
              by omega] using
          payRead
      · simpa [Nat.add_sub_cancel' (Nat.le_refl _), Layout.payloadOffset, Nat.add_comm] using
          readable_within readable (start :=
            Layout.roundUp width.bytes (Layout.maxAlign (q.payloads.shapes width))) (len :=
            pb.length) (by omega)
  · simp at enc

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
      simp only [armAt, TyList.get?, Option.some.injEq] at at_ hk
      subst at_ hk
      cases ts <;> cases rest <;> simp only [Check.armsTy] at h
      all_goals
        first
        | exact ⟨ty, h, fun _ h => h⟩
        | ( obtain ⟨ta, ha⟩ := simExBind_ok h
            obtain ⟨_, hRest⟩ := simExBind_ok ha.2
            exact ⟨ta, ha.1, (join_some hRest.2).1⟩)
    | succ k =>
      cases rest with
      | nil => simp [armAt] at at_
      | cons a' rest =>
        simp only [Check.armsTy] at h
        obtain ⟨_, h1⟩ := simExBind_ok h
        obtain ⟨tr, h2⟩ := simExBind_ok h1.2
        obtain ⟨tk, typed, same⟩ :=
          armsTy_at h2.1 (by simpa [armAt] using at_) (by simpa [TyList.get?] using hk)
        exact ⟨tk, typed, fun t ht => (join_some h2.2).2 t (same t ht)⟩
  | .nil, _, _, _, _, _, _, _, hk => by simp [TyList.get?] at hk
  | .cons _ _, .nil, _, _, _, _, _, at_, _ => by simp [armAt] at at_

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
    simp only [Borrow.borrowArms] at h
    obtain ⟨ra, h1⟩ := simExBind_ok h
    obtain ⟨_, h2⟩ := simExBind_ok h1.2
    obtain ⟨rr, h3⟩ := simExBind_ok h2.2
    cases k with
    | zero =>
      simp only [armAt, TyList.get?, Option.some.injEq] at at_ hk
      subst at_ hk
      exact ⟨ra, h1.1⟩
    | succ k => exact borrowArms_at h3.1 at_ hk
  | .nil, _, _, _, _, _, _, _, hk => by simp [TyList.get?] at hk
  | .cons _ _, .nil, _, _, _, _, _, at_, _ => by simp [armAt] at at_

/-- Borrow checking a list of match arms implies borrow checking the selected arm succeeds. -/
public theorem borrowArms_at_ok (q : BorrowArmQuery) {r : List Borrow.Target}
    (h : Borrow.borrowArms q.ctx q.loans q.live q.payloads q.arms = .ok r)
    (hat : armAt q.arms q.idx = some q.arm) (hpty : q.payloads.get? q.idx = some q.pty) :
    ∃ r', Borrow.borrowExp (q.ctx.push q.pty .payload) q.loans q.live q.arm = .ok r' :=
  borrowArms_at h hat hpty

/-- Fixed environment shared across the recursive chain of lowered match arms. This is data. -/
private structure ArmsChainEnv (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- lowering scope -/
  scope : Scope
  /-- enum payload types -/
  payloads : TyList
  /-- operand holding the enum tag -/
  op : Flat.Operand
  /-- payload memory source -/
  payload : Src
  /-- match destination -/
  dest : Dest
  /-- selected tag value -/
  tag : Nat

/-- The chain of tests that `lowerArms` writes from constructor `k` on runs the arm of the tag
`env.tag`, as the chain of that one arm, from a state that differs from the chain's first only in
temporaries. -/
private theorem arms_ends {w : Nat} (env : ArmsChainEnv w) (G : Flat.Outcome w → Prop) :
    ∀ (arms : ExpList) (k : Nat) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State w),
      lowerArms env.scope env.payloads arms k env.op env.payload env.dest m = .ok (code, m') →
        ChainReady m fst env.op [] env.tag →
        k ≤ env.tag →
        (armAt arms (env.tag - k)).isSome →
        (∀ arm m₀ m₀' armCode,
          armAt arms (env.tag - k) = some arm →
            lowerArms env.scope env.payloads (.cons arm .nil) env.tag env.op env.payload env.dest
                m₀ =
              .ok (armCode, m₀') →
            Alloc.Grows m m₀ →
            Alloc.Grows m₀' m' →
            ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends env.ctx armCode fst' o ∧ G o) →
        ∃ o, Ends env.ctx code fst o ∧ G o
  | .nil, _, _, _, _, _, lowered, _, _, _, _ => by simp [lowerArms] at lowered
  | .cons arm rest, k, m, m', code, fst, lowered, ready, le, hsome, armOk => by
    have ih := arms_ends env G rest (k + 1)
    cases hk : env.payloads.get? k with
    | none => simp [lowerArms, hk, M.bind_ok] at lowered
    | some pty =>
      have lowered' := lowered
      simp only [lowerArms, hk] at lowered'
      obtain ⟨_, a0, hStep0⟩ := simBind_ok lowered'
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hStep0.1
      obtain ⟨armCode, a₁, hArmStep⟩ := simBind_ok hStep0.2
      cases rest with
      | nil =>
        obtain rfl : env.tag = k := by
          cases h : env.tag - k <;>
            simp only [h, armAt, Option.isSome_none, Bool.false_eq_true] at hsome
          omega
        exact
          armOk arm m m' code (by simp [armAt]) lowered (Alloc.Grows.refl _) (Alloc.Grows.refl _)
            fst (OnlyFresh.refl _ _)
      | cons arm' rest =>
        simp only [testEq] at hArmStep
        obtain ⟨tcPair, a₂, hTcStep⟩ := simBind_ok hArmStep.2
        have hTcPure := simFresh_bind_ok hTcStep.1
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hTcPure
        obtain ⟨others, a₄, hOthersStep⟩ := simBind_ok hTcStep.2
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hOthersStep.2
        have single :
          lowerArms env.scope env.payloads (.cons arm .nil) k env.op env.payload env.dest m =
            .ok (armCode, a₁) := by
          simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using hArmStep.1
        have gArm :=
          lowerArms_grows (.cons arm .nil) env.scope env.payloads k env.op env.payload env.dest m
            armCode a₁ single
        have gOthers :=
          lowerArms_grows (.cons arm' rest) env.scope env.payloads (k + 1) env.op env.payload
            env.dest _ others a₄ hOthersStep.1
        have grows₁ := gArm.trans (Alloc.Grows.bump a₁ 1)
        refine
          ready.test (step :=
            ⟨env.ctx, m, fst, env.op, [], env.tag, k, a₁.nextSlot, armCode, others, G⟩)
            ⟨gArm.slots, Nat.lt_of_le_of_lt le ready.small, fun fst₁ fresh₁ word => ?_⟩
        by_cases same : env.tag = k
        · subst same
          simpa using
            armOk arm m a₁ armCode (by simp [armAt]) single (Alloc.Grows.refl _)
              ((Alloc.Grows.bump a₁ 1).trans gOthers) fst₁ fresh₁
        have hSub : env.tag - k = env.tag - (k + 1) + 1 := by omega
        simpa [same] using
          ih _ _ others fst₁ hOthersStep.1
            ⟨ready.w_pos, word, fun j h => Nat.lt_of_lt_of_le (ready.below j h) grows₁.slots,
              ready.small, by simp⟩
            (by omega) (by simpa [hSub, armAt] using hsome)
            (fun arm₀ m₀ m₀' code' at_ low g₀ g₁ fst' fresh =>
              armOk arm₀ m₀ m₀' code' (by simpa [hSub, armAt] using at_) low (grows₁.trans g₀) g₁
                fst' (fresh₁.trans (fresh.mono grows₁.slots)))

/-! ## The `match` -/

/-- Unpacked components of a lowered `matchEnum` arm. This is data. -/
private structure ArmLowered where
  /-- home assigned to the payload variable -/
  vhome : Home
  /-- allocator state after `homeFor` -/
  aHome0 : Alloc
  /-- code computing the payload home's address -/
  homeCode : Flat.Stmt
  /-- destination of the payload home -/
  homeDest : Dest
  /-- allocator state after `homeDest` -/
  aHome : Alloc
  /-- code copying the payload into `homeDest` -/
  bindCode : Flat.Stmt
  /-- allocator state after the copy -/
  aBind : Alloc
  /-- lowered arm body statement -/
  bodyCode : Flat.Stmt
  /-- allocator state after the arm body -/
  aBody : Alloc

/-- Proof obligations connecting `ArmLowered` to `lowerArms`. This is proof-only evidence. -/
private structure ArmLoweredOk (scope : Scope) (pty : Ty) (payload : Src) (dest : Dest) (arm : Exp)
    (allocIn allocOut : Alloc) (armCode : Flat.Stmt) (a : ArmLowered) : Prop where
  /-- `homeFor` succeeds -/
  homeOk : homeFor scope.width pty (borrowsAt 0 arm) allocIn = .ok (a.vhome, a.aHome0)
  /-- `homeDest` succeeds -/
  destOk : Lower.homeDest scope.width pty a.vhome a.aHome0 = .ok ((a.homeCode, a.homeDest), a.aHome)
  /-- `copy` lowers the payload copy into `a.homeDest` -/
  bindOk : copy scope.width pty payload a.homeDest a.aHome = .ok (a.bindCode, a.aBind)
  /-- arm body lowers in the extended scope -/
  bodyOk : lowerExp (scope.push ⟨pty, a.vhome, false⟩) arm dest a.aBind = .ok (a.bodyCode, a.aBody)
  /-- full arm statement equals `seqs [a.homeCode, a.bindCode, a.bodyCode]` -/
  codeEq : seqs [a.homeCode, a.bindCode, a.bodyCode] = armCode
  /-- post-arm allocator restores `dataTop` -/
  afterEq : allocOut = { a.aBody with dataTop := allocIn.dataTop }

/-- A single-arm `lowerArms` lowering decomposes into `ArmLowered` and `ArmLoweredOk`. -/
private theorem lowered_matchArm {scope : Scope} {payloads : TyList} {arm : Exp} {idx : Nat}
    {pty : Ty} :
    ∀ {op : Flat.Operand} {payload : Src} {dest : Dest} {allocIn allocOut : Alloc}
      {armCode : Flat.Stmt},
      payloads.get? idx = some pty →
        lowerArms scope payloads (.cons arm .nil) idx op payload dest allocIn =
          .ok (armCode, allocOut) →
        ∃ a : ArmLowered, ArmLoweredOk scope pty payload dest arm allocIn allocOut armCode a := by
  intro op payload dest allocIn allocOut armCode hk lowA
  simp only [lowerArms_cons, hk] at lowA
  obtain ⟨_, _, h0⟩ := simBind_ok lowA
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h0.1
  obtain ⟨armCode', aW, h1⟩ := simBind_ok h0.2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
  obtain ⟨aIn, inner, afterEq⟩ := withinScope_ok h1.1
  obtain ⟨vhome, aHome0, hHome⟩ := simBind_ok inner
  obtain ⟨hPair, aHome, hDest⟩ := simBind_ok hHome.2
  obtain ⟨bindCode, aBind, hBind⟩ := simBind_ok hDest.2
  obtain ⟨bodyCode, aBody, hBody⟩ := simBind_ok hBind.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hBody.2
  exact
    ⟨⟨vhome, aHome0, hPair.1, hPair.2, aHome, bindCode, aBind, bodyCode, aBody⟩, hHome.1, hDest.1,
      hBind.1, hBody.1, codeEq, afterEq⟩

/-- The enum payload bytes and a memory destination for the arm's fresh home are disjoint. -/
private theorem matchEnum_copy_memApart {width : Width} {run : Run width} {scope : Scope}
    {allocIn aHome : Alloc} {fst fstHome : Flat.State width.bits} :
    ∀ {path : Path} {enumHome : PathHome} {payloads : TyList} {lin : Bool}
      {tag addrSlot addrOff : Nat} {payload : Val} {pty : Ty} {payBytes : List UInt8} {vhome : Home}
      {homeDest : Dest},
      homeIn run scope path = some enumHome →
        enumHome.ty = .enum payloads lin →
        EnumAtInfo run scope fst enumHome payloads tag payload pty payBytes →
        LetHome run scope allocIn aHome ⟨pty, vhome, false⟩ homeDest fstHome →
        (fstHome.frame.slots addrSlot).toNat +
            (addrOff + Layout.payloadOffset width (payloads.shapes width)) =
          enumHome.addr + Layout.payloadOffset width (payloads.shapes width) →
        ∀ t o'' b p,
          Src.mem addrSlot (addrOff + Layout.payloadOffset width (payloads.shapes width)) =
              .mem t o'' →
            homeDest = .mem b p →
            (fstHome.frame.slots t).toNat + o'' + pty.size width ≤
                (fstHome.frame.slots b).toNat + p ∨
              (fstHome.frame.slots b).toNat + p + pty.size width ≤
                (fstHome.frame.slots t).toNat + o'' ∨
              (fstHome.frame.slots t).toNat + o'' = (fstHome.frame.slots b).toNat + p := by
  intro path enumHome payloads lin tag addrSlot addrOff payload pty payBytes vhome homeDest
    homeLookup homeTy enumInfo home srcAt t o'' b p hs hd'
  cases hs
  rw [srcAt]
  have payIn := enumInfo.payIn
  have plen := Ty.encodeIn_length width (homeIn run scope) pty payload payBytes enumInfo.penc
  have hDestMem : DestOk run scope aHome fstHome pty (.mem b p) := by
    have hD := home.dest
    rw [hd'] at hD
    exact hD
  have hAp :=
    hDestMem.freshApart homeLookup (y :=
      enumHome.addr + Layout.payloadOffset width (payloads.shapes width)) ⟨by omega, by omega⟩
  omega

/-- Copying the enum payload into the selected arm's fresh home produces `CopyStoredOut`. -/
private theorem matchEnum_copy_payload {width : Width} {base : ExpSimCtx width} {scrut : Core.Place}
    {arms : ExpList}
    (before : Before base.run base.low base.chk (.matchEnum scrut arms) base.state base.flatState) :
    ∀ {a : ArmLowered} {afterPlace allocIn : Alloc}
      {fstPlace fstTag fstTests fstHome : Flat.State width.bits} {path : Path} {enumHome : PathHome}
      {payloads : TyList} {lin : Bool} {tag addrSlot addrOff : Nat} {payload : Val} {pty : Ty}
      {payBytes : List UInt8},
      Alloc.Grows base.low.before { afterPlace with nextSlot := afterPlace.nextSlot + 1 } →
        Alloc.Grows { afterPlace with nextSlot := afterPlace.nextSlot + 1 } allocIn →
        Alloc.Grows allocIn a.aHome →
        addrSlot < afterPlace.nextSlot →
        homeIn base.run base.low.scope path = some enumHome →
        enumHome.ty = .enum payloads lin →
        (fstPlace.frame.slots addrSlot).toNat + addrOff = enumHome.addr →
        fstTag.frame.slots addrSlot = fstPlace.frame.slots addrSlot →
        OnlyFresh base.low.before { base.flatState with cost := base.flatState.cost + 1 } fstTag →
        OnlyFresh { afterPlace with nextSlot := afterPlace.nextSlot + 1 } fstTag fstTests →
        OnlyFresh allocIn fstTests fstHome →
        EnumAtInfo base.run base.low.scope base.flatState enumHome payloads tag payload pty
          payBytes →
        LetHome base.run base.low.scope allocIn a.aHome ⟨pty, a.vhome, false⟩ a.homeDest fstHome →
        StoreReady base.run base.low.scope a.aHome base.state.tick fstHome pty a.homeDest →
        copy width pty
            (.mem addrSlot (addrOff + Layout.payloadOffset width (payloads.shapes width)))
            a.homeDest a.aHome =
          .ok (a.bindCode, a.aBind) →
        ∃ fstB charged,
          CopyStoredOut base.run.flat (homeIn base.run base.low.scope) a.aHome a.aHome a.aBind pty
            payload a.homeDest a.bindCode fstHome fstB charged := by
  intro a afterPlace allocIn fstPlace fstTag fstTests fstHome path enumHome payloads lin tag
    addrSlot addrOff payload pty payBytes growsTag growsIn growsHome aBelow homeLookup homeTy addrEq
    loadKept freshL freshT freshH enumInfo home readyH bindOk
  have freshA := freshL.trans (freshT.mono growsTag.slots)
  have hAddrLt :
    addrSlot < ({ afterPlace with nextSlot := afterPlace.nextSlot + 1 } : Alloc).nextSlot := by
    dsimp only
    omega
  have aSame : fstHome.frame.slots addrSlot = fstPlace.frame.slots addrSlot := by
    rw [freshH.slots addrSlot (Nat.lt_of_lt_of_le hAddrLt growsIn.slots),
      freshT.slots addrSlot hAddrLt, loadKept]
  have memH : fstHome.mem = base.flatState.mem := by rw [freshH.mem, freshA.mem]
  have fits := (before.inv.tick.pathValue homeLookup).1
  have payIn := enumInfo.payIn
  have srcAt :
    (fstHome.frame.slots addrSlot).toNat +
        (addrOff + Layout.payloadOffset width (payloads.shapes width)) =
      enumHome.addr + Layout.payloadOffset width (payloads.shapes width) := by
    rw [aSame, ← addrEq]
    omega
  exact
    copy_stored_view
      ⟨base.run.flat, homeIn base.run base.low.scope, a.aHome, a.aBind, pty, payload,
        .mem addrSlot (addrOff + Layout.payloadOffset width (payloads.shapes width)), a.homeDest,
        a.bindCode, fstHome⟩
      { grows := Nat.le_refl _, fits := home.dest.fits
        holds :=
          ⟨payBytes, enumInfo.penc, fun _ => by
            rw [srcAt]
            omega, by
            rw [srcAt, memH]
            exact enumInfo.payRd, by
            rw [srcAt, memH]
            exact enumInfo.payRead⟩
        srcBelow := fun n hn => by
          simp only [srcSlots, List.mem_singleton] at hn
          subst hn
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hAddrLt growsIn.slots) growsHome.slots
        destBelow := home.dest.reads
        room := fun b p h pos => by
          dsimp only at h
          have rH := readyH
          rw [h] at rH
          exact DestOk.room rH pos
        pairApart :=
          ⟨nofun, nofun, fun a₁ _ g ha hhd heq => by
            dsimp only at ha hhd
            cases ha
            subst heq
            have h1 := home.slotsAbove addrSlot (by simp [destSlots, hhd])
            have h2 := growsIn.slots
            dsimp only at h2
            omega⟩
        memApart := matchEnum_copy_memApart homeLookup homeTy enumInfo home srcAt } bindOk

/-- The selected enum arm's copied payload satisfies `LetBound`. -/
private theorem matchEnum_arm_bound {width : Width} {base : ExpSimCtx width} {scrut : Core.Place}
    {arms : ExpList}
    (before : Before base.run base.low base.chk (.matchEnum scrut arms) base.state base.flatState) :
    ∀ {a : ArmLowered} {afterPlace allocIn allocOut : Alloc}
      {fstTag fstTests fstHome fstBound : Flat.State width.bits} {payloads : TyList}
      {addrSlot addrOff charged : Nat} {payload : Val} {pty : Ty} {arm : Exp} {armCode : Flat.Stmt},
      ArmLoweredOk base.low.scope pty
          (.mem addrSlot (addrOff + Layout.payloadOffset width (payloads.shapes width)))
          base.low.dest arm allocIn allocOut armCode a →
        Alloc.Grows base.low.before { afterPlace with nextSlot := afterPlace.nextSlot + 1 } →
        Alloc.Grows { afterPlace with nextSlot := afterPlace.nextSlot + 1 } allocIn →
        Alloc.Grows allocIn a.aHome →
        Alloc.Grows a.aHome a.aBind →
        Alloc.Grows allocOut base.low.after →
        OnlyFresh base.low.before { base.flatState with cost := base.flatState.cost + 1 } fstTag →
        OnlyFresh { afterPlace with nextSlot := afterPlace.nextSlot + 1 } fstTag fstTests →
        OnlyFresh allocIn fstTests fstHome →
        LetHome base.run base.low.scope allocIn a.aHome ⟨pty, a.vhome, false⟩ a.homeDest fstHome →
        CopyStoredOut base.run.flat (homeIn base.run base.low.scope) a.aHome a.aHome a.aBind pty
          payload a.homeDest a.bindCode fstHome fstBound charged →
        NormalFinish base.run base.low.scope a.aHome (some pty) a.homeDest fstHome fstBound payload
          base.state.tick →
        (pty = .unit → payload = .unit) →
        LetBound base.run base.low.scope base.low.before a.aBind ⟨pty, a.vhome, false⟩
          base.state.tick payload base.flatState
          { fstBound with cost := fstBound.cost + charged } := by
  intro a afterPlace allocIn allocOut fstTag fstTests fstHome fstBound payloads addrSlot addrOff
    charged payload pty arm armCode aOk growsTag growsIn growsHome growsBind growsOut freshL freshT
    freshH home copyOut nf unitImp
  have gM₀ := growsTag.trans growsIn
  have growsBody := simGrows_lowerExp aOk.bodyOk
  have fitsAll : a.aBody.dataMax ≤ base.run.dataBytes := by
    have hf := growsOut.size
    rw [aOk.afterEq] at hf
    exact Nat.le_trans hf before.fits
  have workAll : a.aBody.work ≤ base.run.work := by
    have hw := growsOut.work
    rw [aOk.afterEq] at hw
    exact Nat.le_trans hw before.workFits
  have freshA := freshL.trans (freshT.mono growsTag.slots)
  let fstR : Flat.State width.bits := { fstBound with cost := fstBound.cost + charged }
  have invR : Inv base.run base.low.scope base.low.before base.state.tick fstR :=
    (nf.inv.realloc before.inv.allocated).withCost
      (by
        simpa [copyOut.stored.cost, freshH.cost, freshA.cost, freshT.cost, State.tick] using
          charge_le before.inv.cost
            (show charged ≤ base.run.work by
              have := copyOut.workLe
              have := growsBody.work
              omega))
  have keepsR :=
    (Keeps.tick.then (freshA.trans (freshH.mono gM₀.slots)).keeps).then
      (Keeps.fromFresh nf.keeps (gM₀.trans growsHome)
        (fun n hn => Nat.le_trans gM₀.slots (home.slotsAbove n hn))
        (fun t cell ht hc s hs pos => by
          cases ht
          have := home.bytesAbove cell hc s hs pos
          have := gM₀.top
          omega))
  exact
    ⟨⟨keepsR.slots, keepsR.bytes⟩, before.inv.allocated,
      (home.fresh a.aBind growsBind (Nat.le_trans growsBody.size fitsAll)).mono gM₀, invR,
      home.holds _ fstR payload (nf.keeps.reads home.dest) unitImp fun cell hc =>
        nf.holds pty cell rfl hc⟩

/-- Binding the copied enum payload and running the arm body finishes via `LetBound.body`. -/
private theorem matchEnum_arm_body {width : Width} {base : ExpSimCtx width} {scrut : Core.Place}
    {arms : ExpList}
    (before : Before base.run base.low base.chk (.matchEnum scrut arms) base.state base.flatState) :
    ∀ {a : ArmLowered} {afterPlace allocIn allocOut : Alloc}
      {fstTag fstTests fstHome fstBound : Flat.State width.bits} {payloads : TyList}
      {tag addrSlot addrOff charged : Nat} {payload : Val} {pty : Ty} {arm : Exp}
      {armCode : Flat.Stmt} {outArm : Core.Outcome},
      ArmsSim width arms →
        Check.armsTy base.chk.ctx payloads arms = .ok base.chk.ty →
        (∃ r,
          Borrow.borrowArms base.chk.ctx base.chk.loans base.chk.liveAfter payloads arms = .ok r) →
        (Exp.matchEnum scrut arms).eval base.run.core base.state = some outArm.pop →
        armAt arms tag = some arm →
        payloads.get? tag = some pty →
        arm.eval base.run.core (base.state.tick.push payload) = some outArm →
        (∀ visit ∈ Borrow.NoAlias.visits base.run.core arm (base.state.tick.push payload),
          VisitOk width base.run.core visit) →
        ArmLoweredOk base.low.scope pty
          (.mem addrSlot (addrOff + Layout.payloadOffset width (payloads.shapes width)))
          base.low.dest arm allocIn allocOut armCode a →
        Alloc.Grows base.low.before { afterPlace with nextSlot := afterPlace.nextSlot + 1 } →
        Alloc.Grows { afterPlace with nextSlot := afterPlace.nextSlot + 1 } allocIn →
        Alloc.Grows allocIn a.aHome →
        Alloc.Grows a.aHome a.aBind →
        Alloc.Grows allocOut base.low.after →
        OnlyFresh base.low.before { base.flatState with cost := base.flatState.cost + 1 } fstTag →
        OnlyFresh { afterPlace with nextSlot := afterPlace.nextSlot + 1 } fstTag fstTests →
        Reaches base.run.flat a.homeCode fstTests fstHome →
        OnlyFresh allocIn fstTests fstHome →
        LetHome base.run base.low.scope allocIn a.aHome ⟨pty, a.vhome, false⟩ a.homeDest fstHome →
        CopyStoredOut base.run.flat (homeIn base.run base.low.scope) a.aHome a.aHome a.aBind pty
          payload a.homeDest a.bindCode fstHome fstBound charged →
        NormalFinish base.run base.low.scope a.aHome (some pty) a.homeDest fstHome fstBound payload
          base.state.tick →
        (pty = .unit → payload = .unit) →
        ∃ o,
          Ends base.run.flat armCode fstTests o ∧
            Finish base.run base.low.scope base.low.before base.chk.ty base.low.dest base.flatState
              outArm.pop o := by
  intro a afterPlace allocIn allocOut fstTag fstTests fstHome fstBound payloads tag addrSlot addrOff
    charged payload pty arm armCode outArm simArms armsTyOk borrowedArms evalMatch hat getTy evalA
    soundArm aOk growsTag growsIn growsHome growsBind growsOut freshL freshT reachH freshH home
    copyOut nf unitImp
  let nv : Var := ⟨pty, a.vhome, false⟩
  have fitsAll : a.aBody.dataMax ≤ base.run.dataBytes := by
    have hf := growsOut.size
    rw [aOk.afterEq] at hf
    exact Nat.le_trans hf before.fits
  have workAll : a.aBody.work ≤ base.run.work := by
    have hw := growsOut.work
    rw [aOk.afterEq] at hw
    exact Nat.le_trans hw before.workFits
  have bound :=
    matchEnum_arm_bound before aOk growsTag growsIn growsHome growsBind growsOut freshL freshT
      freshH home copyOut nf unitImp
  obtain ⟨tk, typedArm, same⟩ := armsTy_at armsTyOk hat getTy
  obtain ⟨_, bArms⟩ := borrowedArms
  obtain ⟨_, borrowArm⟩ := borrowArms_at bArms hat getTy
  have at_ := armAt_some hat
  obtain ⟨fuelBody, fin⟩ :=
    LetBound.body (c :=
      ⟨⟨base.run, base.low.scope, base.low.before, base.state.tick, base.flatState⟩, a.aBind,
        a.aBody, nv, base.low.dest, payload, { fstBound with cost := fstBound.cost + charged }, arm,
        a.bodyCode, base.chk,
        ⟨base.chk.ctx.push pty .payload, tk, base.chk.loans, base.chk.liveAfter⟩, outArm⟩)
      ⟨bound, at_.sim width simArms, soundArm, fun inv dest =>
        { lowered := aOk.bodyOk, fits := fitsAll, workFits := workAll, typed := typedArm,
          borrowed := ⟨_, borrowArm⟩, agrees := before.agrees.push nv rfl,
          callees :=
            before.callees.mono
              ⟨fun x m => by simpa [callSites] using at_.calls x m, fun x m => by
                simpa [externSites] using at_.externs x m, fun x m => by
                simpa [syscallSites] using at_.syscalls x m⟩,
          inv, sound := soundArm, dest },
        before.dest, same, fun v' sig => by
        rw [← before.inv.cells.1]
        exact
          (before.sound _ (visits_self _ _ _)).2 v' outArm.state.pop
            (by
              dsimp only at sig
              rw [evalMatch]
              simp [Outcome.pop, sig]),
        evalA⟩
  refine ⟨_, ?_, fin⟩
  rw [← aOk.codeEq]
  exact Ends.seqs_cons reachH (Ends.seqs_cons copyOut.reach ⟨fin.fueled, fuelBody, rfl⟩)

/-- The selected arm of a `matchEnum` binds its copied payload into a fresh home and finishes via
`LetBound.body`. -/
private theorem matchEnum_arm_sim {width : Width} {base : ExpSimCtx width} {scrut : Core.Place}
    {arms : ExpList}
    (before : Before base.run base.low base.chk (.matchEnum scrut arms) base.state base.flatState) :
    ∀ {afterPlace allocIn allocOut : Alloc} {fstPlace fstTag fstTests : Flat.State width.bits}
      {path : Path} {enumHome : PathHome} {payloads : TyList} {lin : Bool}
      {tag addrSlot addrOff : Nat} {payload : Val} {pty : Ty} {payBytes : List UInt8} {arm : Exp}
      {armCode : Flat.Stmt} {outArm : Core.Outcome},
      ArmsSim width arms →
        Check.armsTy base.chk.ctx payloads arms = .ok base.chk.ty →
        (∃ r,
          Borrow.borrowArms base.chk.ctx base.chk.loans base.chk.liveAfter payloads arms = .ok r) →
        (Exp.matchEnum scrut arms).eval base.run.core base.state = some outArm.pop →
        armAt arms tag = some arm →
        arm.eval base.run.core (base.state.tick.push payload) = some outArm →
        (∀ visit ∈ Borrow.NoAlias.visits base.run.core arm (base.state.tick.push payload),
          VisitOk width base.run.core visit) →
        Alloc.Grows base.low.before { afterPlace with nextSlot := afterPlace.nextSlot + 1 } →
        Alloc.Grows { afterPlace with nextSlot := afterPlace.nextSlot + 1 } allocIn →
        Alloc.Grows allocOut base.low.after →
        addrSlot < afterPlace.nextSlot →
        homeIn base.run base.low.scope path = some enumHome →
        enumHome.ty = .enum payloads lin →
        (fstPlace.frame.slots addrSlot).toNat + addrOff = enumHome.addr →
        fstTag.frame.slots addrSlot = fstPlace.frame.slots addrSlot →
        OnlyFresh base.low.before { base.flatState with cost := base.flatState.cost + 1 } fstTag →
        OnlyFresh { afterPlace with nextSlot := afterPlace.nextSlot + 1 } fstTag fstTests →
        EnumAtInfo base.run base.low.scope base.flatState enumHome payloads tag payload pty
          payBytes →
        lowerArms base.low.scope payloads (.cons arm .nil) tag (.slot afterPlace.nextSlot)
            (.mem addrSlot (addrOff + Layout.payloadOffset width (payloads.shapes width)))
            base.low.dest allocIn =
          .ok (armCode, allocOut) →
        ∃ o,
          Ends base.run.flat armCode fstTests o ∧
            Finish base.run base.low.scope base.low.before base.chk.ty base.low.dest base.flatState
              outArm.pop o := by
  intro afterPlace allocIn allocOut fstPlace fstTag fstTests path enumHome payloads lin tag addrSlot
    addrOff payload pty payBytes arm armCode outArm simArms armsTyOk borrowedArms evalMatch hat
    evalA soundArm growsTag growsIn growsOut aBelow homeLookup homeTy addrEq loadKept freshL freshT
    enumInfo lowA
  obtain ⟨a, aOk⟩ := lowered_matchArm enumInfo.getTy lowA
  have gM₀ := growsTag.trans growsIn
  have growsHome :=
    (grows_homeFor base.low.scope.width pty (borrowsAt 0 arm) allocIn a.vhome a.aHome0
          aOk.homeOk).trans
      (grows_homeDest base.low.scope.width pty a.vhome a.aHome0 (a.homeCode, a.homeDest) a.aHome
        aOk.destOk)
  have growsBind :=
    grows_copy base.low.scope.width pty
      (.mem addrSlot (addrOff + Layout.payloadOffset width (payloads.shapes width))) a.homeDest
      a.aHome a.bindCode a.aBind aOk.bindOk
  have growsBody := simGrows_lowerExp aOk.bodyOk
  have fitsAll : a.aBody.dataMax ≤ base.run.dataBytes := by
    have hf := growsOut.size
    rw [aOk.afterEq] at hf
    exact Nat.le_trans hf before.fits
  have freshA := freshL.trans (freshT.mono growsTag.slots)
  have invT := before.inv.tick
  have invA := (freshA.inv invT).realloc (invT.allocated.grow gM₀)
  obtain ⟨fstH, reachH, hHome⟩ :=
    letHome (c := ⟨base.run, base.low.scope, allocIn, base.state.tick, fstTests⟩) invA
      ⟨⟨pty, a.vhome, false⟩, a.homeCode, a.homeDest, a.aHome⟩
      (homeShape
        ⟨base.low.scope.width, pty, allocIn, a.aHome0, a.aHome, a.vhome, a.homeCode, a.homeDest⟩
        aOk.homeOk aOk.destOk)
      (Nat.le_trans (growsBind.trans growsBody).size fitsAll)
  have readyH : StoreReady base.run base.low.scope a.aHome base.state.tick fstH pty a.homeDest :=
    ⟨(hHome.fresh.inv invA).realloc (invA.allocated.grow growsHome), hHome.home.dest,
      Nat.le_trans (growsBind.trans growsBody).size fitsAll⟩
  have bindOkW := aOk.bindOk
  rw [before.inv.scopeWidth] at bindOkW
  obtain ⟨fstB, charged, copyOut⟩ :=
    matchEnum_copy_payload before growsTag growsIn growsHome aBelow homeLookup homeTy addrEq
      loadKept freshL freshT hHome.fresh enumInfo hHome.home readyH bindOkW
  have unitImp : pty = .unit → payload = .unit := fun h => by
    have penc := enumInfo.penc
    rw [h] at penc
    cases hv : payload <;> simp_all [Ty.encodeIn]
  have nf :=
    NormalFinish.of_finish (q := ⟨base.run, base.low.scope, a.aHome, some pty, a.homeDest, fstH⟩)
      (stored_finish readyH copyOut.stored unitImp)
  exact
    matchEnum_arm_body before simArms armsTyOk borrowedArms evalMatch hat enumInfo.getTy evalA
      soundArm aOk growsTag growsIn growsHome growsBind growsOut freshL freshT reachH hHome.fresh
      hHome.home copyOut nf unitImp

/-- Unpacked lowering components of a `matchEnum` expression. This is data. -/
private structure MatchLowered where
  /-- resolved place result -/
  res : Resolved
  /-- allocator state after `resolvePlace` -/
  afterPlace : Alloc
  /-- base slot of the scrutinee address -/
  addrSlot : Nat
  /-- byte offset of the scrutinee -/
  addrOff : Nat
  /-- variant payload types -/
  payloads : TyList
  /-- linearity flag -/
  lin : Bool
  /-- memory access width for loading the tag -/
  tagW : Flat.Width
  /-- lowered chain of arm tests -/
  chain : Flat.Stmt

/-- Proof obligations connecting `MatchLowered` to `lowerExp`. This is proof-only evidence. -/
private structure MatchLoweredOk (low : Lowered) (scrut : Core.Place) (arms : ExpList)
    (m : MatchLowered) : Prop where
  /-- `resolvePlace` succeeds -/
  rOk : resolvePlace low.scope scrut low.before = .ok (m.res, m.afterPlace)
  /-- resolved location is `.mem m.addrSlot m.addrOff` -/
  locEq : m.res.loc = .mem m.addrSlot m.addrOff
  /-- resolved type is `.enum m.payloads m.lin` -/
  tyEq : m.res.ty = .enum m.payloads m.lin
  /-- tag access width equals `low.scope.width.bytes` -/
  tagBytes : m.tagW.bytes = low.scope.width.bytes
  /-- `lowerArms` produces `m.chain` -/
  chainOk :
    lowerArms low.scope m.payloads arms 0 (.slot m.afterPlace.nextSlot)
        (.mem m.addrSlot
          (m.addrOff + Layout.payloadOffset low.scope.width (m.payloads.shapes low.scope.width)))
        low.dest { m.afterPlace with nextSlot := m.afterPlace.nextSlot + 1 } =
      .ok (m.chain, low.after)
  /-- full match code sequences tick, place code, tag load, and arm chain -/
  codeEq :
    seqs
        [.tick 1, m.res.code, .load m.afterPlace.nextSlot m.tagW (.slot m.addrSlot) m.addrOff,
          m.chain] =
      low.code

/-- A lowered `matchEnum` decomposes into `MatchLowered` and `MatchLoweredOk`. -/
private theorem lowered_matchEnum {low : Lowered} {scrut : Core.Place} {arms : ExpList}
    (h :
      lowerExp low.scope (.matchEnum scrut arms) low.dest low.before = .ok (low.code, low.after)) :
    ∃ m : MatchLowered, MatchLoweredOk low scrut arms m := by
  rw [lowerExp_matchEnum] at h
  obtain ⟨r, afterPlace, hR⟩ := simBind_ok h
  have rest := hR.2
  cases hTy : r.ty with
  | enum payloads lin =>
    cases hLoc : r.loc with
    | mem a o =>
      rw [hTy, hLoc] at rest
      have hAfterTag := simFresh_bind_ok rest
      obtain ⟨tagW, mW, hTag⟩ := simBind_ok hAfterTag
      obtain ⟨tagBytes, rfl⟩ := accessOf_ok hTag.1
      obtain ⟨chain, mChain, hChain⟩ := simBind_ok hTag.2
      obtain ⟨lowCode, rfl⟩ := M.pure_ok.1 hChain.2
      exact
        ⟨⟨r, afterPlace, a, o, payloads, lin, tagW, chain⟩, hR.1, hLoc, hTy, tagBytes, hChain.1,
          lowCode⟩
    | _ =>
      rw [hTy, hLoc] at rest
      exact (M.refuse_ok.1 rest).elim
  | _ =>
    cases hLoc : r.loc <;>
      ( rw [hTy, hLoc] at rest
        exact (M.refuse_ok.1 rest).elim)

/-- Loads the enum tag word from the resolved scrutinee home as a `FreshPhase`. -/
private theorem matchEnum_tag_phase {width : Width} {base : ExpSimCtx width} {scrut : Core.Place}
    {arms : ExpList}
    (before : Before base.run base.low base.chk (.matchEnum scrut arms) base.state base.flatState) :
    ∀ {m : MatchLowered} {fstPlace : Flat.State width.bits} {path : Path} {home : PathHome}
      {tag : Nat} {payload : Val} {pty : Ty} {payBytes : List UInt8},
      MatchLoweredOk base.low scrut arms m →
        PlaceFound base.run base.low.scope base.low.before m.afterPlace m.res
          { base.flatState with cost := base.flatState.cost + 1 } fstPlace path →
        MemLocInfo base.run base.low.scope fstPlace (.enum m.payloads m.lin) path m.addrSlot
          m.addrOff home →
        EnumAtInfo base.run base.low.scope base.flatState home m.payloads tag payload pty payBytes →
        FreshPhase base.run.flat m.afterPlace
          { m.afterPlace with nextSlot := m.afterPlace.nextSlot + 1 }
          (.load m.afterPlace.nextSlot m.tagW (.slot m.addrSlot) m.addrOff) fstPlace fun fstTag =>
          (Flat.Operand.slot m.afterPlace.nextSlot).eval fstTag.frame =
              BitVec.ofNat width.bits tag ∧
            fstTag.frame.slots m.addrSlot = fstPlace.frame.slots m.addrSlot := by
  intro m fstPlace path home tag payload pty payBytes mOk found hView enumInfo
  have fits := (before.inv.tick.pathValue hView.homeEq).1
  have sizeGe := enumInfo.sizeGe
  have wPos := _root_.Millipede.Core.Width.bytes_pos width
  have addrEq : (fstPlace.frame.slots m.addrSlot).toNat + m.addrOff = home.addr :=
    hView.addrEq
      (by
        rw [← hView.tyEq]
        omega)
  have aBelow : m.addrSlot < m.afterPlace.nextSlot := by
    have hb := found.below m.addrSlot
    rw [mOk.locEq] at hb
    exact (hb (by simp [locSlots])).1
  have tagBytes : m.tagW.bytes = width.bytes := by simpa [before.inv.scopeWidth] using mOk.tagBytes
  have tagAt :
    effectiveAddr ((Flat.Operand.slot m.addrSlot).eval fstPlace.frame) m.addrOff = home.addr := by
    rw [Operand.eval_slot, effectiveAddr_of_fits wPos (by omega), addrEq]
  refine
    ⟨_,
      Reaches.load (ctx := base.run.flat) (dst := m.afterPlace.nextSlot) (width := m.tagW) tagAt
        (by
          rw [tagBytes, found.fresh.mem]
          simpa using
            readable_within (before.inv.tick.homeReadable hView.homeEq) (start := 0) (len :=
              width.bytes) (by omega)),
      OnlyFresh.set (Nat.le_refl _) _, Alloc.Grows.bump _ 1, ?_, ?_⟩
  · simp only [Operand.eval_slot, Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat, tagBytes,
      found.fresh.mem]
    rw [enumInfo.tagRead, Layout.bytesToNat_natBytes, Width.pow_bytes,
      Nat.mod_eq_of_lt enumInfo.small]
  · simp [Frame.set_slots, show m.addrSlot ≠ m.afterPlace.nextSlot by omega]

/-- Loading the enum tag from the resolved scrutinee home and running the arm chain finishes the
`matchEnum`. -/
private theorem matchEnum_load_and_run {width : Width} {base : ExpSimCtx width} {scrut : Core.Place}
    {arms : ExpList}
    (before : Before base.run base.low base.chk (.matchEnum scrut arms) base.state base.flatState) :
    ∀ {m : MatchLowered} {fstPlace : Flat.State width.bits} {path : Path} {home : PathHome}
      {tag : Nat} {payload : Val} {arm : Exp} {outArm : Core.Outcome},
      ArmsSim width arms →
        MatchLoweredOk base.low scrut arms m →
        Check.armsTy base.chk.ctx m.payloads arms = .ok base.chk.ty →
        (∃ r,
          Borrow.borrowArms base.chk.ctx base.chk.loans base.chk.liveAfter m.payloads arms =
            .ok r) →
        (Exp.matchEnum scrut arms).eval base.run.core base.state = some outArm.pop →
        base.state.get path = some (.enum tag payload) →
        armAt arms tag = some arm →
        arm.eval base.run.core (base.state.tick.push payload) = some outArm →
        (∀ visit ∈ Borrow.NoAlias.visits base.run.core arm (base.state.tick.push payload),
          VisitOk width base.run.core visit) →
        PlaceFound base.run base.low.scope base.low.before m.afterPlace m.res
          { base.flatState with cost := base.flatState.cost + 1 } fstPlace path →
        MemLocInfo base.run base.low.scope fstPlace (.enum m.payloads m.lin) path m.addrSlot
          m.addrOff home →
        ∃ fuel,
          Finish base.run base.low.scope base.low.before base.chk.ty base.low.dest base.flatState
            outArm.pop (Flat.exec base.run.flat fuel base.low.code base.flatState) := by
  intro m fstPlace path home tag payload arm outArm simArms mOk armsTyOk borrowedArms evalMatch hget
    hat evalA soundArm found hView
  have g₁ := grows_resolvePlace base.low.scope scrut base.low.before m.res m.afterPlace mOk.rOk
  obtain ⟨pty, payBytes, enumInfo⟩ :=
    Inv.enumAtInfo
      ⟨base.low.before, base.state, base.flatState, path, home, m.payloads, m.lin, tag, payload⟩
      ⟨before.inv, hView.homeEq, hView.tyEq, hget⟩
  have wPos := _root_.Millipede.Core.Width.bytes_pos width
  have sizeGe := enumInfo.sizeGe
  dsimp only at sizeGe
  have addrEq : (fstPlace.frame.slots m.addrSlot).toNat + m.addrOff = home.addr :=
    hView.addrEq
      (by
        rw [← hView.tyEq]
        omega)
  have aBelow : m.addrSlot < m.afterPlace.nextSlot := by
    have hb := found.below m.addrSlot
    rw [mOk.locEq] at hb
    exact (hb (by simp [locSlots])).1
  obtain ⟨fstTag, rTag⟩ := matchEnum_tag_phase before mOk found hView enumInfo
  have chainOk := mOk.chainOk
  rw [before.inv.scopeWidth] at chainOk
  obtain ⟨o', ends, goal⟩ :=
    arms_ends
      ⟨base.run.flat, base.low.scope, m.payloads, .slot m.afterPlace.nextSlot,
        .mem m.addrSlot (m.addrOff + Layout.payloadOffset width (m.payloads.shapes width)),
        base.low.dest, tag⟩
      (fun o =>
        Finish base.run base.low.scope base.low.before base.chk.ty base.low.dest base.flatState
          outArm.pop o)
      arms 0 _ _ m.chain fstTag chainOk
      { w_pos := by
          cases width.valid with
          | inl h => omega
          | inr h => omega
        word := rTag.post.1, below := by simp, small := enumInfo.small, casesSmall := by simp }
      (Nat.zero_le _) (by simp [hat])
      (fun arm₀ allocIn allocOut armCode hat₀ lowA growsIn growsOut fstTests freshT => by
        simp only [Nat.sub_zero, hat, Option.some.injEq] at hat₀
        subst hat₀
        exact
          matchEnum_arm_sim before simArms armsTyOk borrowedArms evalMatch hat evalA soundArm
            (g₁.trans rTag.grows) growsIn growsOut aBelow hView.homeEq hView.tyEq addrEq rTag.post.2
            (found.fresh.trans (rTag.fresh.mono g₁.slots)) freshT enumInfo lowA)
  obtain ⟨-, fuel, exec⟩ : Ends base.run.flat base.low.code base.flatState o' := by
    rw [← mOk.codeEq]
    exact
      Ends.seqs_cons (Reaches.tick base.flatState 1)
        (Ends.seqs_cons found.reach (Ends.seqs_cons rTag.reaches ends))
  refine ⟨fuel, ?_⟩
  rw [exec]
  exact goal

/-- A `match` on an enum simulates when its arms do. The scrutinee's code leaves the address of
its home, from which the tag is loaded; `arms_ends` follows the chain of tests to the arm of the
tag, which copies the payload from its offset into a new home as a `let` binds its value, binds it
by `Inv.push`, runs the arm's body, and drops the payload by `LetBound.body`. -/
public theorem matchEnum_sim (width : Width) {scrut : Core.Place} {arms : ExpList}
    (simArms : ArmsSim width arms) : ExpSim width (.matchEnum scrut arms) := by
  intro run low chk st fst out before eval
  obtain ⟨m, mOk⟩ := lowered_matchEnum before.lowered
  have hTyped := before.typed
  simp only [Check.typeOf] at hTyped
  obtain ⟨t, hTP⟩ := simExBind_ok hTyped
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp] at borrowed
  obtain ⟨_, hB1⟩ := simExBind_ok borrowed
  obtain ⟨t', hB2⟩ := simExBind_ok hB1.2
  rw [hB2.1, Except.ok.injEq] at hTP
  obtain ⟨rfl, armsTyOk⟩ := hTP
  have soundAll := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundAll
  have evalMatch := eval
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval soundAll
  cases hres : scrut.resolve width st with
  | none => simp [hres] at eval
  | some path =>
    cases hget : st.get path with
    | none => simp [hres, hget] at eval
    | some v =>
      cases v <;> simp only [hres, hget, reduceCtorEq, Option.map_eq_some_iff] at eval
      rename_i tag payload
      obtain ⟨outArm, evalArms, rfl⟩ := eval
      simp only [hres, hget] at soundAll
      obtain ⟨arm, hat, evalA⟩ := evalArm_some evalArms
      have hPlace := before.placeFound mOk.rOk hB2.1 (by rwa [before.inv.runOk.coreWidth])
      obtain ⟨fst₁, found⟩ := hPlace.found
      rw [← hPlace.ty, mOk.tyEq] at armsTyOk
      have borrowedArms := hB2.2
      rw [← hPlace.ty, mOk.tyEq] at borrowedArms
      have hAt := found.at_
      rw [mOk.locEq, mOk.tyEq] at hAt
      obtain ⟨enumHome, hView⟩ := MemLocInfo.of_locAt hAt
      exact
        matchEnum_load_and_run (base := ⟨run, low, chk, st, fst⟩) before simArms mOk armsTyOk
          ⟨_, borrowedArms⟩ evalMatch hget hat evalA
          (fun visit mem =>
            soundAll visit (List.mem_cons_of_mem _ (by simpa [(armAt_some hat).visit] using mem)))
          found hView

end Millipede.Lower.Sim
