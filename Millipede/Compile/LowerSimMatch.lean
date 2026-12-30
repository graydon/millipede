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

/-- Inputs for unpacking a single lowered `matchEnum` arm. This is data. -/
private structure MatchArmQuery where
  /-- lowering scope -/
  scope : Scope
  /-- enum variant payload types -/
  payloads : TyList
  /-- arm expression -/
  arm : Exp
  /-- variant index -/
  idx : Nat
  /-- tag operand -/
  op : Flat.Operand
  /-- payload source -/
  payload : Src
  /-- match destination -/
  dest : Dest
  /-- allocator before the arm -/
  allocIn : Alloc
  /-- allocator after the arm -/
  allocOut : Alloc
  /-- lowered arm statement -/
  armCode : Flat.Stmt

/-- A single-arm `lowerArms` lowering decomposes into `ArmLowered` and `ArmLoweredOk`. -/
private theorem lowered_matchArm (query : MatchArmQuery) {pty : Ty}
    (hk : query.payloads.get? query.idx = some pty)
    (lowA :
      lowerArms query.scope query.payloads (.cons query.arm .nil) query.idx query.op query.payload
          query.dest query.allocIn =
        .ok (query.armCode, query.allocOut)) :
    ∃ a : ArmLowered,
      ArmLoweredOk query.scope pty query.payload query.dest query.arm query.allocIn query.allocOut
        query.armCode a := by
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

/-- Fixed context of a `matchEnum` expression after resolving the scrutinee and loading its tag.
This is data. -/
private structure MatchArmCtx (width : Width) where
  /-- shared expression simulation context for the match -/
  base : ExpSimCtx width
  /-- Flat state after resolving the scrutinee place -/
  fstPlace : Flat.State width.bits
  /-- Flat state after loading the tag -/
  fstTag : Flat.State width.bits
  /-- scrutinee place -/
  scrut : Core.Place
  /-- resolved Core path -/
  path : Path
  /-- memory home of the scrutinee enum -/
  enumHome : PathHome
  /-- variant payload types -/
  payloads : TyList
  /-- linearity flag -/
  lin : Bool
  /-- active variant tag -/
  tag : Nat
  /-- active variant payload value -/
  payload : Val
  /-- active variant payload type -/
  pty : Ty
  /-- encoded payload bytes -/
  payBytes : List UInt8
  /-- match arms -/
  arms : ExpList
  /-- selected arm expression -/
  arm : Exp
  /-- Core outcome of the selected arm -/
  outArm : Core.Outcome
  /-- base slot of the scrutinee address -/
  addrSlot : Nat
  /-- byte offset of the scrutinee -/
  addrOff : Nat
  /-- allocator state after resolving the scrutinee -/
  afterPlace : Alloc

/-- Proof obligations for executing the selected arm of a `matchEnum`. This is proof-only
evidence. -/
private structure MatchArmReady {width : Width} (c : MatchArmCtx width) : Prop where
  /-- pre-state invariant for the match -/
  before :
    Before c.base.run c.base.low c.base.chk (.matchEnum c.scrut c.arms) c.base.state
      c.base.flatState
  /-- simulation hypothesis for all arms -/
  simArms : ArmsSim width c.arms
  /-- arms typecheck to `c.base.chk.ty` -/
  armsTyOk : Check.armsTy c.base.chk.ctx c.payloads c.arms = .ok c.base.chk.ty
  /-- arms pass borrow checking -/
  borrowedArms :
    ∃ r,
      Borrow.borrowArms c.base.chk.ctx c.base.chk.loans c.base.chk.liveAfter c.payloads c.arms =
        .ok r
  /-- match evaluates to `c.outArm.pop` -/
  evalMatch : (Exp.matchEnum c.scrut c.arms).eval c.base.run.core c.base.state = some c.outArm.pop
  /-- selected arm is at index `c.tag` -/
  hat : armAt c.arms c.tag = some c.arm
  /-- selected arm evaluates to `c.outArm` -/
  evalA : c.arm.eval c.base.run.core (c.base.state.tick.push c.payload) = some c.outArm
  /-- every arm visit is sound -/
  soundArm :
    ∀ visit ∈ Borrow.NoAlias.visits c.base.run.core c.arm (c.base.state.tick.push c.payload),
      VisitOk width c.base.run.core visit
  /-- allocator growth from `c.base.low.before` through the tag slot -/
  growsTag :
    Alloc.Grows c.base.low.before { c.afterPlace with nextSlot := c.afterPlace.nextSlot + 1 }
  /-- base slot lies below `c.afterPlace.nextSlot` -/
  aBelow : c.addrSlot < c.afterPlace.nextSlot
  /-- scrutinee memory home lookup -/
  homeLookup : homeIn c.base.run c.base.low.scope c.path = some c.enumHome
  /-- scrutinee home type is `.enum c.payloads c.lin` -/
  homeTy : c.enumHome.ty = .enum c.payloads c.lin
  /-- resolved base slot plus offset equals `c.enumHome.addr` -/
  addrEq : (c.fstPlace.frame.slots c.addrSlot).toNat + c.addrOff = c.enumHome.addr
  /-- tag load kept the scrutinee base slot -/
  loadKept : c.fstTag.frame.slots c.addrSlot = c.fstPlace.frame.slots c.addrSlot
  /-- only temporaries changed from ticked `c.base.flatState` to `c.fstTag` -/
  freshL :
    OnlyFresh c.base.low.before { c.base.flatState with cost := c.base.flatState.cost + 1 } c.fstTag
  /-- decoded enum byte layout at `c.enumHome` -/
  enumInfo :
    EnumAtInfo c.base.run c.base.low.scope c.base.flatState c.enumHome c.payloads c.tag c.payload
      c.pty c.payBytes

/-- Inputs for simulating one selected lowered arm starting from post-test state `fstTests`. This
is data. -/
private structure SelectedArmIn {width : Width} (c : MatchArmCtx width) where
  /-- allocator state at entry to the arm -/
  allocIn : Alloc
  /-- allocator state after the arm -/
  allocOut : Alloc
  /-- lowered arm statement -/
  armCode : Flat.Stmt
  /-- Flat state after the tag comparison tests -/
  fstTests : Flat.State width.bits

/-- Data for copying the enum payload into a selected arm's fresh home. This is data. -/
private structure CopyPayloadIn {width : Width} (c : MatchArmCtx width) where
  /-- unpacked arm lowering -/
  armLow : ArmLowered
  /-- allocator state at arm entry -/
  allocIn : Alloc
  /-- Flat state after tag tests -/
  fstTests : Flat.State width.bits
  /-- Flat state after computing the home address -/
  fstHome : Flat.State width.bits

/-- Proof obligations for `matchEnum_copy_payload`. This is proof-only evidence. -/
private structure CopyPayloadReady {width : Width} {c : MatchArmCtx width} (inp : CopyPayloadIn c) :
    Prop where
  /-- outer match arm readiness -/
  ready : MatchArmReady c
  /-- allocator grew from tag load to arm entry -/
  growsIn : Alloc.Grows { c.afterPlace with nextSlot := c.afterPlace.nextSlot + 1 } inp.allocIn
  /-- tag tests changed only temporaries -/
  freshT :
    OnlyFresh { c.afterPlace with nextSlot := c.afterPlace.nextSlot + 1 } c.fstTag inp.fstTests
  /-- home address setup changed only temporaries -/
  freshH : OnlyFresh inp.allocIn inp.fstTests inp.fstHome
  /-- allocated variable home -/
  home :
    LetHome c.base.run c.base.low.scope inp.allocIn inp.armLow.aHome
      ⟨c.pty, inp.armLow.vhome, false⟩ inp.armLow.homeDest inp.fstHome
  /-- payload copy lowered -/
  bindOk :
    copy width c.pty
        (.mem c.addrSlot (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)))
        inp.armLow.homeDest inp.armLow.aHome =
      .ok (inp.armLow.bindCode, inp.armLow.aBind)
  /-- home allocation grew the allocator -/
  growsHome : Alloc.Grows inp.allocIn inp.armLow.aHome
  /-- home destination is store-ready -/
  readyH :
    StoreReady c.base.run c.base.low.scope inp.armLow.aHome c.base.state.tick inp.fstHome c.pty
      inp.armLow.homeDest

/-- The enum payload bytes and a memory destination for the arm's fresh home are disjoint. -/
private theorem matchEnum_copy_memApart {width : Width} {c : MatchArmCtx width}
    {inp : CopyPayloadIn c} (ok : CopyPayloadReady inp)
    (srcAt :
      (inp.fstHome.frame.slots c.addrSlot).toNat +
          (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)) =
        c.enumHome.addr + Layout.payloadOffset width (c.payloads.shapes width)) :
    ∀ t o'' b p,
      Src.mem c.addrSlot (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)) =
          .mem t o'' →
        inp.armLow.homeDest = .mem b p →
        (inp.fstHome.frame.slots t).toNat + o'' + c.pty.size width ≤
            (inp.fstHome.frame.slots b).toNat + p ∨
          (inp.fstHome.frame.slots b).toNat + p + c.pty.size width ≤
            (inp.fstHome.frame.slots t).toNat + o'' ∨
          (inp.fstHome.frame.slots t).toNat + o'' = (inp.fstHome.frame.slots b).toNat + p := by
  intro t o'' b p hs hd'
  cases hs
  rw [srcAt]
  have payIn := ok.ready.enumInfo.payIn
  have plen :=
    Ty.encodeIn_length width (homeIn c.base.run c.base.low.scope) c.pty c.payload c.payBytes
      ok.ready.enumInfo.penc
  have hSize : c.enumHome.ty.size width = (Ty.enum c.payloads c.lin).size width := by
    rw [ok.ready.homeTy]
  have hDestMem :
    DestOk c.base.run c.base.low.scope inp.armLow.aHome inp.fstHome c.pty (.mem b p) := by
    have hD := ok.home.dest
    rw [hd'] at hD
    exact hD
  have hAp :=
    hDestMem.freshApart ok.ready.homeLookup (y :=
      c.enumHome.addr + Layout.payloadOffset width (c.payloads.shapes width))
      ⟨by omega, by
        rw [hSize]
        omega⟩
  omega

/-- Copying the enum payload into the selected arm's fresh home produces `CopyStoredOut`. -/
private theorem matchEnum_copy_payload {width : Width} {c : MatchArmCtx width}
    {inp : CopyPayloadIn c} (ok : CopyPayloadReady inp) :
    ∃ fstB charged,
      CopyStoredOut c.base.run.flat (homeIn c.base.run c.base.low.scope) inp.armLow.aHome
        inp.armLow.aHome inp.armLow.aBind c.pty c.payload inp.armLow.homeDest inp.armLow.bindCode
        inp.fstHome fstB charged := by
  have freshA := ok.ready.freshL.trans (ok.freshT.mono ok.ready.growsTag.slots)
  have hAddrLt :
    c.addrSlot <
      ({ c.afterPlace with nextSlot := c.afterPlace.nextSlot + 1 } : Alloc).nextSlot := by
    dsimp only
    have := ok.ready.aBelow
    omega
  have aSame : inp.fstHome.frame.slots c.addrSlot = c.fstPlace.frame.slots c.addrSlot := by
    rw [ok.freshH.slots c.addrSlot (Nat.lt_of_lt_of_le hAddrLt ok.growsIn.slots),
      ok.freshT.slots c.addrSlot hAddrLt, ok.ready.loadKept]
  have memH : inp.fstHome.mem = c.base.flatState.mem := by rw [ok.freshH.mem, freshA.mem]
  have fits := (ok.ready.before.inv.tick.pathValue ok.ready.homeLookup).1
  have payIn := ok.ready.enumInfo.payIn
  have srcAt :
    (inp.fstHome.frame.slots c.addrSlot).toNat +
        (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)) =
      c.enumHome.addr + Layout.payloadOffset width (c.payloads.shapes width) := by
    rw [aSame, ← ok.ready.addrEq]
    omega
  exact
    copy_stored_view
      ⟨c.base.run.flat, homeIn c.base.run c.base.low.scope, inp.armLow.aHome, inp.armLow.aBind,
        c.pty, c.payload,
        .mem c.addrSlot (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)),
        inp.armLow.homeDest, inp.armLow.bindCode, inp.fstHome⟩
      { grows := Nat.le_refl _, fits := ok.home.dest.fits
        holds :=
          ⟨c.payBytes, ok.ready.enumInfo.penc, fun _ => by
            rw [srcAt]
            omega, by
            rw [srcAt, memH]
            exact ok.ready.enumInfo.payRd, by
            rw [srcAt, memH]
            exact ok.ready.enumInfo.payRead⟩
        srcBelow := fun n hn => by
          simp only [srcSlots, List.mem_singleton] at hn
          subst hn
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hAddrLt ok.growsIn.slots) ok.growsHome.slots
        destBelow := ok.home.dest.reads
        room := fun b p h pos => by
          dsimp only at h
          have rH := ok.readyH
          rw [h] at rH
          exact DestOk.room rH pos
        pairApart :=
          ⟨nofun, nofun, fun a₁ _ g ha hhd heq => by
            dsimp only at ha hhd
            cases ha
            subst heq
            have h1 := ok.home.slotsAbove c.addrSlot (by simp [destSlots, hhd])
            have h2 := ok.growsIn.slots
            dsimp only at h2
            have := ok.ready.aBelow
            omega⟩
        memApart := matchEnum_copy_memApart ok srcAt } ok.bindOk

/-- Context for unpacking `stored_finish` into a named view. This is data. -/
private structure StoredFinishCtx (width : Width) where
  /-- invariant state context before storing -/
  invCtx : InvStateCtx width
  /-- Flat state after storing -/
  fstAfter : Flat.State width.bits
  /-- stored value type -/
  ty : Ty
  /-- stored value -/
  val : Val
  /-- destination written by the store -/
  dest : Dest

/-- Named wrapper around `stored_finish` avoiding multi-field destructuring. This is proof-only
evidence. -/
private structure StoredFinishView {width : Width} (s : StoredFinishCtx width) : Prop where
  /-- storage outside the destination is kept -/
  keeps :
    Keeps s.invCtx.run s.invCtx.scope s.invCtx.alloc (some s.ty) s.dest s.invCtx.flatState
      s.fstAfter
  /-- state invariant holds after storing -/
  inv : Inv s.invCtx.run s.invCtx.scope s.invCtx.alloc s.invCtx.state s.fstAfter
  /-- destination cell holds `s.val` -/
  holds :
    ∀ cell,
      destCell s.fstAfter s.ty s.dest = some cell →
        Holds width (homeIn s.invCtx.run s.invCtx.scope) s.fstAfter cell s.val

/-- `stored_finish` yields a named `StoredFinishView` bundle. -/
private theorem stored_finish_view {width : Width} {s : StoredFinishCtx width}
    (ready :
      StoreReady s.invCtx.run s.invCtx.scope s.invCtx.alloc s.invCtx.state s.invCtx.flatState s.ty
        s.dest)
    (stored :
      Stored (homeIn s.invCtx.run s.invCtx.scope) s.invCtx.alloc s.ty s.val s.invCtx.flatState
        s.fstAfter s.dest)
    (unitImp : s.ty = .unit → s.val = .unit) : StoredFinishView s := by
  have nf :=
    NormalFinish.of_finish (q :=
      ⟨s.invCtx.run, s.invCtx.scope, s.invCtx.alloc, some s.ty, s.dest, s.invCtx.flatState⟩)
      (stored_finish ready stored unitImp)
  exact ⟨nf.keeps, nf.inv, fun cell hc => nf.holds s.ty cell rfl hc⟩

/-- Proof obligations for executing the selected lowered arm. This is proof-only evidence. -/
private structure SelectedArmReady {width : Width} {c : MatchArmCtx width} (sel : SelectedArmIn c) :
    Prop where
  /-- outer match arm readiness -/
  ready : MatchArmReady c
  /-- single-arm lowering succeeds -/
  lowA :
    lowerArms c.base.low.scope c.payloads (.cons c.arm .nil) c.tag (.slot c.afterPlace.nextSlot)
        (.mem c.addrSlot (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)))
        c.base.low.dest sel.allocIn =
      .ok (sel.armCode, sel.allocOut)
  /-- allocator grew from tag load to arm entry -/
  growsIn : Alloc.Grows { c.afterPlace with nextSlot := c.afterPlace.nextSlot + 1 } sel.allocIn
  /-- allocator grew from arm exit to match exit -/
  growsOut : Alloc.Grows sel.allocOut c.base.low.after
  /-- tag tests changed only temporaries -/
  freshT :
    OnlyFresh { c.afterPlace with nextSlot := c.afterPlace.nextSlot + 1 } c.fstTag sel.fstTests

/-- Data for running the selected arm's body after copying the payload into its fresh home. This
is data. -/
private structure ArmBodyIn {width : Width} (c : MatchArmCtx width) where
  /-- selected arm metadata -/
  sel : SelectedArmIn c
  /-- unpacked arm lowering -/
  armLow : ArmLowered
  /-- Flat state after home address setup -/
  fstHome : Flat.State width.bits
  /-- Flat state after copying the payload -/
  fstBound : Flat.State width.bits
  /-- work charged by the payload copy -/
  charged : Nat

/-- Proof obligations for `matchEnum_arm_body`. This is proof-only evidence. -/
private structure ArmBodyReady {width : Width} {c : MatchArmCtx width} (inp : ArmBodyIn c) :
    Prop where
  /-- selected arm readiness -/
  selReady : SelectedArmReady inp.sel
  /-- unpacked lowering evidence -/
  aOk :
    ArmLoweredOk c.base.low.scope c.pty
      (.mem c.addrSlot (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)))
      c.base.low.dest c.arm inp.sel.allocIn inp.sel.allocOut inp.sel.armCode inp.armLow
  /-- home allocation grew the allocator -/
  growsHome : Alloc.Grows inp.sel.allocIn inp.armLow.aHome
  /-- payload copy grew the allocator -/
  growsBind : Alloc.Grows inp.armLow.aHome inp.armLow.aBind
  /-- home address setup reached `inp.fstHome` -/
  reachH : Reaches c.base.run.flat inp.armLow.homeCode inp.sel.fstTests inp.fstHome
  /-- home address setup changed only temporaries -/
  freshH : OnlyFresh inp.sel.allocIn inp.sel.fstTests inp.fstHome
  /-- allocated variable home -/
  home :
    LetHome c.base.run c.base.low.scope inp.sel.allocIn inp.armLow.aHome
      ⟨c.pty, inp.armLow.vhome, false⟩ inp.armLow.homeDest inp.fstHome
  /-- payload copy outcome -/
  copyOut :
    CopyStoredOut c.base.run.flat (homeIn c.base.run c.base.low.scope) inp.armLow.aHome
      inp.armLow.aHome inp.armLow.aBind c.pty c.payload inp.armLow.homeDest inp.armLow.bindCode
      inp.fstHome inp.fstBound inp.charged
  /-- `stored_finish` view of the post-copy state -/
  finishView :
    StoredFinishView
      ⟨⟨c.base.run, c.base.low.scope, inp.armLow.aHome, c.base.state.tick, inp.fstHome⟩,
        inp.fstBound, c.pty, c.payload, inp.armLow.homeDest⟩
  /-- `Unit` payload type implies `.unit` payload value -/
  unitImp : c.pty = .unit → c.payload = .unit

/-- The selected enum arm's copied payload satisfies `LetBound`. -/
private theorem matchEnum_arm_bound {width : Width} {c : MatchArmCtx width} {inp : ArmBodyIn c}
    (ok : ArmBodyReady inp) :
    LetBound c.base.run c.base.low.scope c.base.low.before inp.armLow.aBind
      ⟨c.pty, inp.armLow.vhome, false⟩ c.base.state.tick c.payload c.base.flatState
      { inp.fstBound with cost := inp.fstBound.cost + inp.charged } := by
  have ready := ok.selReady.ready
  let nv : Var := ⟨c.pty, inp.armLow.vhome, false⟩
  have gM₀ := ready.growsTag.trans ok.selReady.growsIn
  have growsBody := simGrows_lowerExp ok.aOk.bodyOk
  have fitsAll : inp.armLow.aBody.dataMax ≤ c.base.run.dataBytes := by
    have hf := ok.selReady.growsOut.size
    rw [ok.aOk.afterEq] at hf
    exact Nat.le_trans hf ready.before.fits
  have workAll : inp.armLow.aBody.work ≤ c.base.run.work := by
    have hw := ok.selReady.growsOut.work
    rw [ok.aOk.afterEq] at hw
    exact Nat.le_trans hw ready.before.workFits
  have freshA := ready.freshL.trans (ok.selReady.freshT.mono ready.growsTag.slots)
  let fstR : Flat.State width.bits := { inp.fstBound with cost := inp.fstBound.cost + inp.charged }
  have invR : Inv c.base.run c.base.low.scope c.base.low.before c.base.state.tick fstR :=
    (ok.finishView.inv.realloc ready.before.inv.allocated).withCost
      (by
        simpa [ok.copyOut.stored.cost, ok.freshH.cost, freshA.cost, ok.selReady.freshT.cost,
          State.tick] using
          charge_le ready.before.inv.cost
            (show inp.charged ≤ c.base.run.work
              by
              have hWork := ok.copyOut.workLe
              have := growsBody.work
              omega))
  have keepsR :=
    (Keeps.tick.then (freshA.trans (ok.freshH.mono gM₀.slots)).keeps).then
      (Keeps.fromFresh ok.finishView.keeps (gM₀.trans ok.growsHome)
        (fun n hn => Nat.le_trans gM₀.slots (ok.home.slotsAbove n hn))
        (fun t cell ht hc s hs pos => by
          cases ht
          have := ok.home.bytesAbove cell hc s hs pos
          have := gM₀.top
          dsimp only
          omega))
  exact
    ⟨⟨keepsR.slots, keepsR.bytes⟩, ready.before.inv.allocated,
      (ok.home.fresh inp.armLow.aBind ok.growsBind (Nat.le_trans growsBody.size fitsAll)).mono gM₀,
      invR,
      ok.home.holds _ fstR c.payload (ok.finishView.keeps.reads ok.home.dest) ok.unitImp
        ok.finishView.holds⟩

/-- Binding the copied enum payload and running the arm body finishes via `LetBound.body`. -/
private theorem matchEnum_arm_body {width : Width} {c : MatchArmCtx width} {inp : ArmBodyIn c}
    (ok : ArmBodyReady inp) :
    ∃ o,
      Ends c.base.run.flat inp.sel.armCode inp.sel.fstTests o ∧
        Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
          c.base.flatState c.outArm.pop o := by
  have ready := ok.selReady.ready
  let nv : Var := ⟨c.pty, inp.armLow.vhome, false⟩
  have fitsAll : inp.armLow.aBody.dataMax ≤ c.base.run.dataBytes := by
    have hf := ok.selReady.growsOut.size
    rw [ok.aOk.afterEq] at hf
    exact Nat.le_trans hf ready.before.fits
  have workAll : inp.armLow.aBody.work ≤ c.base.run.work := by
    have hw := ok.selReady.growsOut.work
    rw [ok.aOk.afterEq] at hw
    exact Nat.le_trans hw ready.before.workFits
  obtain ⟨tk, typedArm, same⟩ := armsTy_at ready.armsTyOk ready.hat ready.enumInfo.getTy
  obtain ⟨_, bArms⟩ := ready.borrowedArms
  obtain ⟨_, borrowArm⟩ := borrowArms_at bArms ready.hat ready.enumInfo.getTy
  have at_ := armAt_some ready.hat
  obtain ⟨fuelBody, fin⟩ :=
    LetBound.body (c :=
      ⟨⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick, c.base.flatState⟩,
        inp.armLow.aBind, inp.armLow.aBody, nv, c.base.low.dest, c.payload,
        { inp.fstBound with cost := inp.fstBound.cost + inp.charged }, c.arm, inp.armLow.bodyCode,
        c.base.chk,
        ⟨c.base.chk.ctx.push c.pty .payload, tk, c.base.chk.loans, c.base.chk.liveAfter⟩, c.outArm⟩)
      ⟨matchEnum_arm_bound ok, at_.sim width ready.simArms, ready.soundArm, fun inv dest =>
        { lowered := ok.aOk.bodyOk, fits := fitsAll, workFits := workAll, typed := typedArm,
          borrowed := ⟨_, borrowArm⟩,
          agrees := ready.before.agrees.push ⟨c.pty, inp.armLow.vhome, false⟩ rfl,
          callees :=
            ready.before.callees.mono
              ⟨fun x m => by simpa [callSites] using at_.calls x m, fun x m => by
                simpa [externSites] using at_.externs x m, fun x m => by
                simpa [syscallSites] using at_.syscalls x m⟩,
          inv, sound := ready.soundArm, dest },
        ready.before.dest, same, fun v' sig => by
        rw [← ready.before.inv.cells.1]
        exact
          (ready.before.sound _ (visits_self _ _ _)).2 v' c.outArm.state.pop
            (by
              dsimp only at sig
              rw [ready.evalMatch]
              simp [Outcome.pop, sig]),
        ready.evalA⟩
  refine ⟨_, ?_, fin⟩
  rw [← ok.aOk.codeEq]
  exact Ends.seqs_cons ok.reachH (Ends.seqs_cons ok.copyOut.reach ⟨fin.fueled, fuelBody, rfl⟩)

/-- The selected arm of a `matchEnum` binds its copied payload into a fresh home and finishes via
`LetBound.body`. -/
private theorem matchEnum_arm_sim {width : Width} {c : MatchArmCtx width} {sel : SelectedArmIn c}
    (selReady : SelectedArmReady sel) :
    ∃ o,
      Ends c.base.run.flat sel.armCode sel.fstTests o ∧
        Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
          c.base.flatState c.outArm.pop o := by
  have ready := selReady.ready
  obtain ⟨a, aOk⟩ :=
    lowered_matchArm
      ⟨c.base.low.scope, c.payloads, c.arm, c.tag, .slot c.afterPlace.nextSlot,
        .mem c.addrSlot (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)),
        c.base.low.dest, sel.allocIn, sel.allocOut, sel.armCode⟩
      ready.enumInfo.getTy selReady.lowA
  dsimp only at aOk
  let nv : Var := ⟨c.pty, a.vhome, false⟩
  have gM₀ := ready.growsTag.trans selReady.growsIn
  have growsHome :=
    (grows_homeFor c.base.low.scope.width c.pty (borrowsAt 0 c.arm) sel.allocIn a.vhome a.aHome0
          aOk.homeOk).trans
      (grows_homeDest c.base.low.scope.width c.pty a.vhome a.aHome0 (a.homeCode, a.homeDest) a.aHome
        aOk.destOk)
  have growsBind :=
    grows_copy c.base.low.scope.width c.pty
      (.mem c.addrSlot (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)))
      a.homeDest a.aHome a.bindCode a.aBind aOk.bindOk
  have growsBody := simGrows_lowerExp aOk.bodyOk
  have fitsAll : a.aBody.dataMax ≤ c.base.run.dataBytes := by
    have hf := selReady.growsOut.size
    rw [aOk.afterEq] at hf
    exact Nat.le_trans hf ready.before.fits
  have freshA := ready.freshL.trans (selReady.freshT.mono ready.growsTag.slots)
  have invT := ready.before.inv.tick
  have invA := (freshA.inv invT).realloc (invT.allocated.grow gM₀)
  obtain ⟨fstH, reachH, hHome⟩ :=
    letHome (c := ⟨c.base.run, c.base.low.scope, sel.allocIn, c.base.state.tick, sel.fstTests⟩) invA
      ⟨nv, a.homeCode, a.homeDest, a.aHome⟩
      (homeShape
        ⟨c.base.low.scope.width, c.pty, sel.allocIn, a.aHome0, a.aHome, a.vhome, a.homeCode,
          a.homeDest⟩
        aOk.homeOk aOk.destOk)
      (Nat.le_trans (growsBind.trans growsBody).size fitsAll)
  have readyH :
    StoreReady c.base.run c.base.low.scope a.aHome c.base.state.tick fstH c.pty a.homeDest :=
    ⟨(hHome.fresh.inv invA).realloc (invA.allocated.grow growsHome), hHome.home.dest,
      Nat.le_trans (growsBind.trans growsBody).size fitsAll⟩
  have bindOkW := aOk.bindOk
  rw [ready.before.inv.scopeWidth] at bindOkW
  obtain ⟨fstB, charged, copyOut⟩ :=
    matchEnum_copy_payload (inp := ⟨a, sel.allocIn, sel.fstTests, fstH⟩)
      ⟨ready, selReady.growsIn, selReady.freshT, hHome.fresh, hHome.home, bindOkW, growsHome,
        readyH⟩
  have unitImp : c.pty = .unit → c.payload = .unit := fun h => by
    have penc := ready.enumInfo.penc
    rw [h] at penc
    cases hv : c.payload <;> simp_all [Ty.encodeIn]
  exact
    matchEnum_arm_body (inp := ⟨sel, a, fstH, fstB, charged⟩)
      ⟨selReady, aOk, growsHome, growsBind, reachH, hHome.fresh, hHome.home, copyOut,
        stored_finish_view (s :=
          ⟨⟨c.base.run, c.base.low.scope, a.aHome, c.base.state.tick, fstH⟩, fstB, c.pty, c.payload,
            a.homeDest⟩)
          readyH copyOut.stored unitImp,
        unitImp⟩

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

/-- Context for loading the scrutinee tag and running the arm chain after resolving the
scrutinee place. This is data. -/
private structure MatchTagCtx (width : Width) where
  /-- shared expression simulation context for the match -/
  base : ExpSimCtx width
  /-- Flat state after resolving the scrutinee place -/
  fstPlace : Flat.State width.bits
  /-- scrutinee place -/
  scrut : Core.Place
  /-- resolved Core path -/
  path : Path
  /-- scrutinee memory home -/
  home : PathHome
  /-- enum tag value -/
  tag : Nat
  /-- enum payload value -/
  payload : Val
  /-- match arms -/
  arms : ExpList
  /-- selected arm expression -/
  arm : Exp
  /-- Core outcome of the selected arm -/
  outArm : Core.Outcome
  /-- unpacked lowering of the match -/
  matchLow : MatchLowered

/-- Proof obligations for `matchEnum_load_and_run`. This is proof-only evidence. -/
private structure MatchTagReady {width : Width} (c : MatchTagCtx width) : Prop where
  /-- pre-state invariant for the match -/
  before :
    Before c.base.run c.base.low c.base.chk (.matchEnum c.scrut c.arms) c.base.state
      c.base.flatState
  /-- simulation hypothesis for all arms -/
  simArms : ArmsSim width c.arms
  /-- unpacked lowering evidence -/
  mOk : MatchLoweredOk c.base.low c.scrut c.arms c.matchLow
  /-- arms typecheck -/
  armsTyOk : Check.armsTy c.base.chk.ctx c.matchLow.payloads c.arms = .ok c.base.chk.ty
  /-- arms borrow-check -/
  borrowedArms :
    ∃ r,
      Borrow.borrowArms c.base.chk.ctx c.base.chk.loans c.base.chk.liveAfter c.matchLow.payloads
          c.arms =
        .ok r
  /-- match evaluates to `c.outArm.pop` -/
  evalMatch : (Exp.matchEnum c.scrut c.arms).eval c.base.run.core c.base.state = some c.outArm.pop
  /-- scrutinee evaluates to `Val.enum c.tag c.payload` -/
  hget : c.base.state.get c.path = some (.enum c.tag c.payload)
  /-- selected arm is at `c.tag` -/
  hat : armAt c.arms c.tag = some c.arm
  /-- selected arm evaluates to `c.outArm` -/
  evalA : c.arm.eval c.base.run.core (c.base.state.tick.push c.payload) = some c.outArm
  /-- every arm visit is sound -/
  soundArm :
    ∀ visit ∈ Borrow.NoAlias.visits c.base.run.core c.arm (c.base.state.tick.push c.payload),
      VisitOk width c.base.run.core visit
  /-- scrutinee place was found at `c.fstPlace` -/
  found :
    PlaceFound c.base.run c.base.low.scope c.base.low.before c.matchLow.afterPlace c.matchLow.res
      { c.base.flatState with cost := c.base.flatState.cost + 1 } c.fstPlace c.path
  /-- scrutinee memory home lookup -/
  homeLookup : homeIn c.base.run c.base.low.scope c.path = some c.home
  /-- scrutinee home has the enum type -/
  homeTy : c.home.ty = .enum c.matchLow.payloads c.matchLow.lin
  /-- resolved base slot plus offset equals `c.home.addr` when non-empty -/
  addr :
    0 < (Ty.enum c.matchLow.payloads c.matchLow.lin).size width →
      (c.fstPlace.frame.slots c.matchLow.addrSlot).toNat + c.matchLow.addrOff = c.home.addr

/-- Width in bytes is positive for every valid target width. -/
private theorem width_bytes_pos (width : Width) : 0 < width.bytes := by
  cases width.valid with
  | inl h => simp [Width.bytes, h]
  | inr h => simp [Width.bytes, h]

/-- Data witnesses produced by loading the enum tag word. This is data. -/
private structure MatchTagData (width : Width) where
  /-- payload type for the matched variant -/
  pty : Ty
  /-- encoded payload bytes -/
  payBytes : List UInt8
  /-- Flat state after loading the tag word -/
  fstTag : Flat.State width.bits

/-- Outcome of loading the enum tag word from the scrutinee home. This is proof-only evidence. -/
private structure MatchTagLoaded {width : Width} (c : MatchTagCtx width) (d : MatchTagData width) :
    Prop where
  /-- decoded enum invariant info -/
  enumInfo :
    EnumAtInfo c.base.run c.base.low.scope c.base.flatState c.home c.matchLow.payloads c.tag
      c.payload d.pty d.payBytes
  /-- tag load statement reaches `d.fstTag` -/
  load :
    Reaches c.base.run.flat
      (.load c.matchLow.afterPlace.nextSlot c.matchLow.tagW (.slot c.matchLow.addrSlot)
        c.matchLow.addrOff)
      c.fstPlace d.fstTag
  /-- loaded tag slot holds `c.tag` -/
  tagWord :
    (Flat.Operand.slot c.matchLow.afterPlace.nextSlot).eval d.fstTag.frame =
      BitVec.ofNat width.bits c.tag
  /-- arm execution readiness at `d.fstTag` -/
  armReady :
    MatchArmReady
      ⟨c.base, c.fstPlace, d.fstTag, c.scrut, c.path, c.home, c.matchLow.payloads, c.matchLow.lin,
        c.tag, c.payload, d.pty, d.payBytes, c.arms, c.arm, c.outArm, c.matchLow.addrSlot,
        c.matchLow.addrOff, c.matchLow.afterPlace⟩

/-- Loading the enum tag word from the resolved scrutinee home establishes `MatchTagLoaded`. -/
private theorem matchEnum_tag_load {width : Width} (c : MatchTagCtx width)
    (ready : MatchTagReady c) : ∃ d : MatchTagData width, MatchTagLoaded c d := by
  have g₁ :=
    grows_resolvePlace c.base.low.scope c.scrut c.base.low.before c.matchLow.res
      c.matchLow.afterPlace ready.mOk.rOk
  obtain ⟨pty, payBytes, enumInfo⟩ :=
    Inv.enumAtInfo
      ⟨c.base.low.before, c.base.state, c.base.flatState, c.path, c.home, c.matchLow.payloads,
        c.matchLow.lin, c.tag, c.payload⟩
      ⟨ready.before.inv, ready.homeLookup, ready.homeTy, ready.hget⟩
  have fits := (ready.before.inv.tick.pathValue ready.homeLookup).1
  have sizeGe := enumInfo.sizeGe
  dsimp only at sizeGe
  have wPos := width_bytes_pos width
  have addrEq :
    (c.fstPlace.frame.slots c.matchLow.addrSlot).toNat + c.matchLow.addrOff = c.home.addr :=
    ready.addr
      (by
        rw [← ready.homeTy]
        omega)
  have aBelow : c.matchLow.addrSlot < c.matchLow.afterPlace.nextSlot := by
    have hb := ready.found.below c.matchLow.addrSlot
    rw [ready.mOk.locEq] at hb
    exact (hb (by simp [locSlots])).1
  have tagBytes : c.matchLow.tagW.bytes = width.bytes := by
    simpa [ready.before.inv.scopeWidth] using ready.mOk.tagBytes
  have tagAt :
    effectiveAddr ((Flat.Operand.slot c.matchLow.addrSlot).eval c.fstPlace.frame)
        c.matchLow.addrOff =
      c.home.addr := by
    rw [Operand.eval_slot, effectiveAddr_of_fits wPos (by omega), addrEq]
  let fstTag : Flat.State width.bits :=
    { c.fstPlace with
      frame :=
        c.fstPlace.frame.set c.matchLow.afterPlace.nextSlot
          (BitVec.ofNat width.bits (c.fstPlace.mem.readNat c.home.addr c.matchLow.tagW.bytes)) }
  refine
    ⟨⟨pty, payBytes, fstTag⟩, enumInfo,
      Reaches.load (ctx := c.base.run.flat) (dst := c.matchLow.afterPlace.nextSlot) (width :=
        c.matchLow.tagW) tagAt
        (by
          rw [tagBytes, ready.found.fresh.mem]
          simpa using
            readable_within (ready.before.inv.tick.homeReadable ready.homeLookup) (start := 0)
              (len := width.bytes) (by omega)),
      by
      simp only [fstTag, Operand.eval_slot, Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat,
        tagBytes, ready.found.fresh.mem]
      rw [enumInfo.tagRead, Layout.bytesToNat_natBytes, Width.pow_bytes,
        Nat.mod_eq_of_lt enumInfo.small],
      ⟨ready.before, ready.simArms, ready.armsTyOk, ready.borrowedArms, ready.evalMatch, ready.hat,
        ready.evalA, ready.soundArm, g₁.trans (Alloc.Grows.bump _ 1), aBelow, ready.homeLookup,
        ready.homeTy, addrEq, by
        change (c.fstPlace.frame.set c.matchLow.afterPlace.nextSlot _).slots c.matchLow.addrSlot = _
        rw [Frame.set_slots]
        split
        · omega
        · rfl,
        ready.found.fresh.trans
          (OnlyFresh.set (alloc := c.base.low.before) g₁.slots
            (BitVec.ofNat width.bits (c.fstPlace.mem.readNat c.home.addr c.matchLow.tagW.bytes))),
        enumInfo⟩⟩

/-- Loading the enum tag from the resolved scrutinee home and running the arm chain finishes the
`matchEnum`. -/
private theorem matchEnum_load_and_run {width : Width} (c : MatchTagCtx width)
    (ready : MatchTagReady c) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState c.outArm.pop
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  obtain ⟨d, loaded⟩ := matchEnum_tag_load c ready
  have chainOk := ready.mOk.chainOk
  rw [ready.before.inv.scopeWidth] at chainOk
  obtain ⟨o', ends, goal⟩ :=
    arms_ends
      ⟨c.base.run.flat, c.base.low.scope, c.matchLow.payloads, .slot c.matchLow.afterPlace.nextSlot,
        .mem c.matchLow.addrSlot
          (c.matchLow.addrOff + Layout.payloadOffset width (c.matchLow.payloads.shapes width)),
        c.base.low.dest, c.tag⟩
      (fun o =>
        Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
          c.base.flatState c.outArm.pop o)
      c.arms 0 _ _ c.matchLow.chain d.fstTag chainOk
      { w_pos := by
          cases width.valid with
          | inl h => omega
          | inr h => omega
        word := loaded.tagWord, below := by simp, small := loaded.enumInfo.small,
        casesSmall := by simp } (Nat.zero_le _) (by simp [ready.hat])
      (fun arm₀ allocIn allocOut armCode hat₀ lowA growsIn growsOut fstTests freshT => by
        simp only [Nat.sub_zero, ready.hat, Option.some.injEq] at hat₀
        subst hat₀
        exact
          matchEnum_arm_sim (sel := ⟨allocIn, allocOut, armCode, fstTests⟩)
            ⟨loaded.armReady, lowA, growsIn, growsOut, freshT⟩)
  obtain ⟨-, fuel, exec⟩ : Ends c.base.run.flat c.base.low.code c.base.flatState o' := by
    rw [← ready.mOk.codeEq]
    exact
      Ends.seqs_cons (Reaches.tick c.base.flatState 1)
        (Ends.seqs_cons ready.found.reach (Ends.seqs_cons loaded.load ends))
  refine ⟨fuel, ?_⟩
  rw [exec]
  exact goal

/-- Query bundling inputs for extracting a `MemHomeView` from `LocAt`. This is data. -/
private structure MemHomeQuery (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- Flat state holding the address slot -/
  fst : Flat.State width.bits
  /-- expected type of the memory home -/
  ty : Ty
  /-- resolved Core path -/
  path : Path
  /-- base address slot -/
  addrSlot : Nat
  /-- byte offset from base address slot -/
  addrOff : Nat

/-- Named view of the memory-home components of `LocAt` on `.mem`. This is proof-only evidence. -/
private structure MemHomeView {width : Width} (q : MemHomeQuery width) (home : PathHome) :
    Prop where
  /-- path resolves to `home` -/
  lookup : homeIn q.run q.scope q.path = some home
  /-- home has type `q.ty` -/
  tyEq : home.ty = q.ty
  /-- resolved base slot plus offset equals `home.addr` when non-empty -/
  addrEq : 0 < q.ty.size width → (q.fst.frame.slots q.addrSlot).toNat + q.addrOff = home.addr

/-- `LocAt` on `.mem` yields a named `MemHomeView`. -/
private theorem locAt_mem_view {width : Width} {q : MemHomeQuery width}
    (h : LocAt q.run q.scope q.fst q.ty q.path (.mem q.addrSlot q.addrOff)) :
    ∃ home, MemHomeView q home := by
  obtain ⟨home, hLoc⟩ := h
  exact ⟨home, by constructor <;> grind⟩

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
      obtain ⟨enumHome, hView⟩ :=
        locAt_mem_view (q :=
          ⟨run, low.scope, fst₁, .enum m.payloads m.lin, path, m.addrSlot, m.addrOff⟩) hAt
      exact
        matchEnum_load_and_run
          ⟨⟨run, low, chk, st, fst⟩, fst₁, scrut, path, enumHome, tag, payload, arms, arm, outArm,
            m⟩
          ⟨before, simArms, mOk, armsTyOk, ⟨_, borrowedArms⟩, evalMatch, hget, hat, evalA,
            fun visit mem =>
            soundAll visit (List.mem_cons_of_mem _ (by simpa [(armAt_some hat).visit] using mem)),
            found, hView.lookup, hView.tyEq, hView.addrEq⟩

end Millipede.Lower.Sim
