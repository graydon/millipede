module

import Millipede.Compile.LowerSimPlace
import Millipede.Compile.LowerSimLet
public import Millipede.Compile.LowerSimSwitch

/-!
# The simulation of a `match` on an enum

`matchEnum_sim` proves that a `match` on an enum simulates when its arms do. Its code resolves
the scrutinee's place by `resolvePlace_found`, loads the tag word from the start of the enum's
bytes, and runs the chain of tests that `lowerArms` writes, one per arm but the last, which
`TagChain.ends` from `LowerSimSwitch` follows to the arm of the tag. That arm binds a copy of
the payload, which `Inv.enumAtInfo` finds at the payload's offset in the enum's bytes, in a new
home via `letHome`, and `ScopeBracket.run` from `LowerSimScope` pushes the payload variable,
runs the arm body, and pops it again.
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
  obtain ⟨_, bytes, pv⟩ :=
    Inv.pathValue_view (ctx := ⟨run, scope, q.alloc, q.st, q.fst⟩) hq.inv hq.homeEq
  have get' := pv.get
  rw [hq.getEq, Option.some.injEq] at get'
  subst get'
  have enc := pv.enc
  have read := pv.read
  have len :=
    Ty.encodeIn_length width (homeIn run scope) q.home.ty (.enum q.tag q.payload) bytes enc
  have readable := Inv.homeReadable (c := ⟨run, scope, q.alloc, q.st, q.fst⟩) hq.inv hq.homeEq
  simp only [hq.tyEq, Ty.encodeIn] at enc len readable
  split at enc
  · next small =>
      obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.1 enc
      obtain ⟨pty, hget, penc⟩ := Option.bind_eq_some_iff.1 ((encodeAtIn_eq _ _ _).symm.trans hpb)
      have off := Layout.roundUp_ge width.bytes _ (Layout.maxAlign_pos (q.payloads.shapes width))
      simp only [Layout.enumBytes, Layout.payloadOffset, List.length_append, Memory.natBytes_length,
        Layout.zeros_length] at len off read
      let pad := Layout.zeros (Layout.payloadOffset width (q.payloads.shapes width) - width.bytes)
      let tail :=
        Layout.zeros
          ((Layout.enumShape width (q.payloads.shapes width)).size -
            Layout.payloadOffset width (q.payloads.shapes width) -
            pb.length)
      have read' :
        q.fst.mem.readBytes q.home.addr
            (Memory.natBytes q.tag width.bytes ++ pad ++ pb ++ tail).length =
          Memory.natBytes q.tag width.bytes ++ pad ++ pb ++ tail := by
        simpa [pad, tail, List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read
      have tagRead :=
        readBytes_part (pre := []) (part := Memory.natBytes q.tag width.bytes) (post :=
          pad ++ pb ++ tail) (by simpa [List.append_assoc] using read')
      have payRead :=
        readBytes_part (pre := Memory.natBytes q.tag width.bytes ++ pad) (part := pb) (post := tail)
          read'
      simp only [pad, List.length_append, Memory.natBytes_length, Layout.zeros_length,
        List.length_nil, Nat.add_zero] at tagRead payRead
      refine
        ⟨pty, pb, small, by
          rw [hq.tyEq]
          omega, by simpa using tagRead, hget, penc, by
          rw [hq.tyEq]
          simp only [Layout.payloadOffset]
          omega, by
          simpa [Layout.payloadOffset,
            show
                width.bytes +
                    (Layout.roundUp width.bytes (Layout.maxAlign (q.payloads.shapes width)) -
                      width.bytes) =
                  Layout.roundUp width.bytes (Layout.maxAlign (q.payloads.shapes width))
                by omega] using
            payRead,
          by
          simpa [Nat.add_sub_cancel' (Nat.le_refl _), Layout.payloadOffset, Nat.add_comm] using
            readable_within readable (start :=
              Layout.roundUp width.bytes (Layout.maxAlign (q.payloads.shapes width))) (len :=
              pb.length) (by omega)⟩
  · simp at enc

/-! ## Arm typing and borrowing -/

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
        obtain ⟨_, h1⟩ := simExBind_ok (by simpa only [Check.armsTy] using h)
        obtain ⟨_, h2⟩ := simExBind_ok h1.2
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
  | .cons _ _, .cons _ _, k, _, _, _, h, at_, hk => by
    obtain ⟨ra, h1⟩ := simExBind_ok (by simpa only [Borrow.borrowArms] using h)
    obtain ⟨_, h2⟩ := simExBind_ok h1.2
    obtain ⟨_, h3⟩ := simExBind_ok h2.2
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

/-! ## The `match` -/

/-- Shared context of a `matchEnum` expression after resolving the scrutinee place and loading
its tag word. This is data. -/
private structure MatchCtx (width : Width) where
  /-- shared expression simulation context for the match -/
  base : ExpSimCtx width
  /-- Flat state after resolving the scrutinee place -/
  fstPlace : Flat.State width.bits
  /-- Flat state after loading the tag word -/
  fstTag : Flat.State width.bits
  /-- scrutinee place -/
  scrut : Core.Place
  /-- resolved Core path -/
  path : Path
  /-- memory home of the scrutinee enum -/
  enumHome : PathHome
  /-- variant payload types -/
  payloads : TyList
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
  /-- tag load width -/
  tagW : Flat.Width
  /-- lowered arm dispatch chain -/
  chain : Flat.Stmt

/-- Allocator state after reserving the enum tag slot. -/
private abbrev MatchCtx.tagAlloc {width : Width} (c : MatchCtx width) : Alloc :=
  { c.afterPlace with nextSlot := c.afterPlace.nextSlot + 1 }

/-- Memory source operand pointing to the active enum's payload bytes. -/
private abbrev MatchCtx.paySrc {width : Width} (c : MatchCtx width) : Src :=
  .mem c.addrSlot (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width))

/-- Whole-match `Finish` postcondition for `c`. -/
private abbrev MatchCtx.finish {width : Width} (c : MatchCtx width) (o : Flat.Outcome width.bits) :
    Prop :=
  Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
    c.base.flatState c.outArm.pop o

/-- Proof obligations held across the tag chain and selected arm execution of a `matchEnum`. This
is proof-only evidence. -/
private structure MatchCtx.Ok {width : Width} (c : MatchCtx width) : Prop where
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
  growsTag : Alloc.Grows c.base.low.before c.tagAlloc
  /-- base slot lies below `c.afterPlace.nextSlot` -/
  aBelow : c.addrSlot < c.afterPlace.nextSlot
  /-- scrutinee memory home lookup -/
  homeLookup : homeIn c.base.run c.base.low.scope c.path = some c.enumHome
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

/-- Selected arm data and proof obligations delivered by `TagChain.ends` to `matchEnum_arm_sim`.
This is a mix of data and proof obligations. -/
private structure SelectedArm {width : Width} (c : MatchCtx width) where
  /-- allocator state at entry to the arm -/
  allocIn : Alloc
  /-- allocator state after the arm -/
  allocOut : Alloc
  /-- lowered arm statement -/
  armCode : Flat.Stmt
  /-- Flat state after the tag comparison tests -/
  fstTests : Flat.State width.bits
  /-- single-arm lowering succeeds -/
  lowA :
    lowerArms c.base.low.scope c.payloads (.cons c.arm .nil) c.tag (.slot c.afterPlace.nextSlot)
        c.paySrc c.base.low.dest allocIn =
      .ok (armCode, allocOut)
  /-- allocator grew from tag load to arm entry -/
  growsIn : Alloc.Grows c.tagAlloc allocIn
  /-- allocator grew from arm exit to match exit -/
  growsOut : Alloc.Grows allocOut c.base.low.after
  /-- tag tests changed only temporaries -/
  freshT : OnlyFresh c.tagAlloc c.fstTag fstTests

/-- Unpacked payload-home and copy evidence for a selected enum arm. This is a mix of data and
proof obligations. -/
private structure MatchArmHome {width : Width} {c : MatchCtx width} (sel : SelectedArm c) where
  /-- home assigned to the payload variable -/
  vhome : Home
  /-- destination of the payload home -/
  homeDest : Dest
  /-- allocator state after `homeDest` -/
  aHome : Alloc
  /-- code copying the payload into `homeDest` -/
  bindCode : Flat.Stmt
  /-- allocator state after the copy -/
  aBind : Alloc
  /-- Flat state after home address setup -/
  fstHome : Flat.State width.bits
  /-- home address setup changed only temporaries -/
  freshH : OnlyFresh sel.allocIn sel.fstTests fstHome
  /-- allocated variable home -/
  home :
    LetHome c.base.run c.base.low.scope sel.allocIn aHome ⟨c.pty, vhome, false⟩ homeDest fstHome
  /-- payload copy lowered -/
  bindOk : copy width c.pty c.paySrc homeDest aHome = .ok (bindCode, aBind)
  /-- home allocation grew the allocator -/
  growsHome : Alloc.Grows sel.allocIn aHome
  /-- home destination is store-ready -/
  readyH : StoreReady c.base.run c.base.low.scope aHome c.base.state.tick fstHome c.pty homeDest
  /-- allocator after payload copy fits data block -/
  fitsBind : aBind.dataMax ≤ c.base.run.dataBytes
  /-- allocator after payload copy fits work budget -/
  workBind : aBind.work ≤ c.base.run.work

/-- Copying the enum payload into the selected arm's fresh home produces `CopyStoredOut`. -/
private theorem matchEnum_copy_payload {width : Width} {c : MatchCtx width} {sel : SelectedArm c}
    (ok : c.Ok) (ah : MatchArmHome sel) :
    ∃ fstB charged,
      CopyStoredOut c.base.run.flat (homeIn c.base.run c.base.low.scope) ah.aHome ah.aHome ah.aBind
        c.pty c.payload ah.homeDest ah.bindCode ah.fstHome fstB charged := by
  have freshA := ok.freshL.trans (sel.freshT.mono ok.growsTag.slots)
  have hAddrLt : c.addrSlot < c.tagAlloc.nextSlot := Nat.lt_succ_of_lt ok.aBelow
  have aSame : ah.fstHome.frame.slots c.addrSlot = c.fstPlace.frame.slots c.addrSlot := by
    rw [ah.freshH.slots c.addrSlot (Nat.lt_of_lt_of_le hAddrLt sel.growsIn.slots),
      sel.freshT.slots c.addrSlot hAddrLt, ok.loadKept]
  have memH : ah.fstHome.mem = c.base.flatState.mem := by rw [ah.freshH.mem, freshA.mem]
  have fits :=
    (Inv.pathValue (c :=
        ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state, c.base.flatState⟩)
        ok.before.inv ok.homeLookup).1
  have payIn := ok.enumInfo.payIn
  have srcAt :
    (ah.fstHome.frame.slots c.addrSlot).toNat +
        (c.addrOff + Layout.payloadOffset width (c.payloads.shapes width)) =
      c.enumHome.addr + Layout.payloadOffset width (c.payloads.shapes width) := by
    rw [aSame, ← ok.addrEq]
    omega
  refine
    copy_stored_view
      ⟨c.base.run.flat, homeIn c.base.run c.base.low.scope, ah.aHome, ah.aBind, c.pty, c.payload,
        c.paySrc, ah.homeDest, ah.bindCode, ah.fstHome⟩
      { grows := Nat.le_refl _, fits := ah.home.dest.fits
        holds :=
          ⟨c.payBytes, ok.enumInfo.penc, fun _ => by
            rw [srcAt]
            omega, by simpa only [srcAt, memH] using ok.enumInfo.payRd, by
            simpa only [srcAt, memH] using ok.enumInfo.payRead⟩
        srcBelow := fun n hn => by
          rw [List.mem_singleton.1 hn]
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hAddrLt sel.growsIn.slots) ah.growsHome.slots
        destBelow := ah.home.dest.reads
        room := fun _b _p h pos => by
          dsimp only at h
          exact DestOk.room (by simpa only [h] using ah.readyH) pos
        pairApart :=
          ⟨nofun, nofun, fun _s _o _d ha hhd heq => by
            cases ha
            dsimp only at hhd
            subst heq
            have h1 := ah.home.slotsAbove c.addrSlot (by simp [destSlots, hhd])
            have h2 := sel.growsIn.slots
            have := ok.aBelow
            dsimp only [MatchCtx.tagAlloc] at h2
            omega⟩
        memApart := fun _s _o b p hs hd' => by
          cases hs
          dsimp only at hd'
          rw [srcAt]
          have plen := Ty.encodeIn_length width _ c.pty c.payload c.payBytes ok.enumInfo.penc
          have hD := ah.home.dest
          rw [hd'] at hD
          have hAp :=
            hD.freshApart ok.homeLookup (y :=
              c.enumHome.addr + Layout.payloadOffset width (c.payloads.shapes width))
              ⟨by omega, by
                dsimp only
                omega⟩
          dsimp only at hAp ⊢
          omega }
      ah.bindOk

/-- Copies the payload into `ah`'s home via `matchEnum_copy_payload` and constructs
`ScopeBracket.Ready` for the arm body. -/
private theorem matchEnum_bind_bracket {width : Width} {c : MatchCtx width} {sel : SelectedArm c}
    (ok : c.Ok) (ah : MatchArmHome sel) :
    ∃ fstR,
      Reaches c.base.run.flat ah.bindCode ah.fstHome fstR ∧
        ScopeBracket.Ready
          ⟨⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick, c.base.flatState⟩,
            ah.aBind, ⟨c.pty, ah.vhome, false⟩, c.base.low.dest, c.payload, fstR⟩ := by
  have gM₀ := ok.growsTag.trans sel.growsIn
  have growsBind :=
    grows_copy width c.pty c.paySrc ah.homeDest ah.aHome ah.bindCode ah.aBind ah.bindOk
  have freshA := ok.freshL.trans (sel.freshT.mono ok.growsTag.slots)
  obtain ⟨fstB, charged, copyOut⟩ := matchEnum_copy_payload ok ah
  have unitImp : c.pty = .unit → c.payload = .unit := fun h => by
    have penc := ok.enumInfo.penc
    rw [h] at penc
    cases hv : c.payload <;> simp_all [Ty.encodeIn]
  obtain ⟨kCopy, hNormCopy⟩ := stored_finish ah.readyH copyOut.stored unitImp
  obtain ⟨_, invCopy, holdsCopy⟩ := hNormCopy
  let fstR : Flat.State width.bits := { fstB with cost := fstB.cost + charged }
  have invR : Inv c.base.run c.base.low.scope c.base.low.before c.base.state.tick fstR :=
    (invCopy.realloc ok.before.inv.allocated).withCost
      (by
        simpa [copyOut.stored.cost, ah.freshH.cost, freshA.cost, sel.freshT.cost, State.tick] using
          charge_le ok.before.inv.cost
            (show charged ≤ c.base.run.work by
              have := copyOut.workLe
              have := ah.workBind
              omega))
  have keepsR :=
    Keeps.then (env := ⟨c.base.run, c.base.low.scope, c.base.low.before⟩)
      (Keeps.then (env := ⟨c.base.run, c.base.low.scope, c.base.low.before⟩) Keeps.tick
        (freshA.trans (ah.freshH.mono gM₀.slots)).keeps)
      (Keeps.fromFresh (k :=
        ⟨⟨c.base.run, c.base.low.scope, c.base.low.before⟩, ah.homeDest, ah.fstHome, fstB, ah.aHome,
          some c.pty⟩)
        kCopy (gM₀.trans ah.growsHome)
        (fun n hn => Nat.le_trans gM₀.slots (ah.home.slotsAbove n hn)) fun _ cell ht hc s hs pos =>
        by
        cases ht
        have := ah.home.bytesAbove cell hc s hs pos
        have := gM₀.top
        dsimp only
        omega)
  exact
    ⟨fstR, copyOut.reach, ⟨keepsR.slots, keepsR.bytes⟩, ok.before.inv.allocated,
      (ah.home.fresh ah.aBind growsBind ah.fitsBind).mono gM₀, invR,
      ah.home.holds _ fstR c.payload (kCopy.reads ah.home.dest) unitImp
        (fun cell hc => holdsCopy c.pty cell rfl hc)⟩

/-- Calls inside the selected enum arm lie within the enclosing `matchEnum`. -/
private theorem matchEnum_arm_sites {width : Width} {c : MatchCtx width} (ok : c.Ok) :
    SitesWithin c.arm (.matchEnum c.scrut c.arms) :=
  let at_ := armAt_some ok.hat
  ⟨fun x m => by simpa [callSites] using at_.calls x m, fun x m => by
    simpa [externSites] using at_.externs x m, fun x m => by
    simpa [syscallSites] using at_.syscalls x m⟩

/-- Context for running a selected `matchEnum` arm body inside `ScopeBracket.run`. This is data. -/
private structure MatchArmBody (width : Width) where
  /-- enclosing match context -/
  c : MatchCtx width
  /-- allocator state at arm body entry -/
  aBind : Alloc
  /-- allocator state after lowering the arm body -/
  aBody : Alloc
  /-- home of the bound payload variable -/
  vhome : Home
  /-- lowered Flat code of the arm body -/
  bodyCode : Flat.Stmt
  /-- Flat state after copying the payload into its home -/
  fstR : Flat.State width.bits
  /-- data-block top restored on scope exit -/
  dTop : Nat

/-- Runs the selected arm body inside `ScopeBracket.run` once its payload variable is bound. -/
private theorem matchEnum_arm_body {width : Width} {b : MatchArmBody width} (ok : b.c.Ok)
    (hBody :
      lowerExp (b.c.base.low.scope.push ⟨b.c.pty, b.vhome, false⟩) b.c.arm b.c.base.low.dest
          b.aBind =
        .ok (b.bodyCode, b.aBody))
    (hOut : Alloc.Grows { b.aBody with dataTop := b.dTop } b.c.base.low.after)
    (bracketReady :
      ScopeBracket.Ready
        ⟨⟨b.c.base.run, b.c.base.low.scope, b.c.base.low.before, b.c.base.state.tick,
            b.c.base.flatState⟩,
          b.aBind, ⟨b.c.pty, b.vhome, false⟩, b.c.base.low.dest, b.c.payload, b.fstR⟩) :
    ∃ fuel, b.c.finish (Flat.exec b.c.base.run.flat fuel b.bodyCode b.fstR) := by
  obtain ⟨tk, typedArm, same⟩ := armsTy_at ok.armsTyOk ok.hat ok.enumInfo.getTy
  obtain ⟨_, bArms⟩ := ok.borrowedArms
  obtain ⟨_, borrowArm⟩ := borrowArms_at bArms ok.hat ok.enumInfo.getTy
  exact
    ScopeBracket.run (sb :=
      ⟨⟨⟨b.c.base.run, b.c.base.low.scope, b.c.base.low.before, b.c.base.state.tick,
            b.c.base.flatState⟩,
          b.aBind, ⟨b.c.pty, b.vhome, false⟩, b.c.base.low.dest, b.c.payload, b.fstR⟩,
        b.aBody, b.c.arm, b.bodyCode, b.c.base.chk,
        ⟨b.c.base.chk.ctx.push b.c.pty .payload, tk, b.c.base.chk.loans, b.c.base.chk.liveAfter⟩,
        b.c.outArm⟩)
      ⟨bracketReady, (armAt_some ok.hat).sim width ok.simArms, ok.soundArm, fun inv dest =>
        ⟨hBody, Nat.le_trans hOut.size ok.before.fits, Nat.le_trans hOut.work ok.before.workFits,
          typedArm, ⟨_, borrowArm⟩, ok.before.agrees.push ⟨b.c.pty, b.vhome, false⟩ rfl,
          ok.before.callees.mono (matchEnum_arm_sites ok), inv, ok.soundArm, dest⟩,
        ok.before.dest, same, fun v' sig => by
        dsimp only at sig
        rw [← ok.before.inv.cells.1]
        exact
          (ok.before.sound _ (visits_self _ _ _)).2 v' b.c.outArm.state.pop
            (by
              rw [ok.evalMatch]
              simp [Outcome.pop, sig]),
        ok.evalA⟩

/-- The selected arm of a `matchEnum` binds its copied payload into a fresh home via `letHome`
and `matchEnum_bind_bracket`, then executes the arm body via `ScopeBracket.run`. -/
private theorem matchEnum_arm_sim {width : Width} {c : MatchCtx width} (ok : c.Ok)
    (sel : SelectedArm c) : ∃ o, Ends c.base.run.flat sel.armCode sel.fstTests o ∧ c.finish o := by
  obtain ⟨_, _, h0⟩ := simBind_ok (by simpa only [lowerArms_cons, ok.enumInfo.getTy] using sel.lowA)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h0.1
  obtain ⟨_, _, h1⟩ := simBind_ok h0.2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
  obtain ⟨_, inner, afterEq⟩ := withinScope_ok h1.1
  obtain ⟨vhome, aHome0, hHome⟩ := simBind_ok inner
  obtain ⟨hPair, aHome, hDest⟩ := simBind_ok hHome.2
  obtain ⟨bindCode, aBind, hBind⟩ := simBind_ok hDest.2
  obtain ⟨bodyCode, aBody, hBody⟩ := simBind_ok hBind.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hBody.2
  let nv : Var := ⟨c.pty, vhome, false⟩
  have gM₀ := ok.growsTag.trans sel.growsIn
  have growsHome :=
    (grows_homeFor c.base.low.scope.width c.pty (borrowsAt 0 c.arm) sel.allocIn vhome aHome0
          hHome.1).trans
      (grows_homeDest c.base.low.scope.width c.pty vhome aHome0 hPair aHome hDest.1)
  have growsBind := grows_copy c.base.low.scope.width c.pty _ hPair.2 aHome bindCode aBind hBind.1
  have growsBody := simGrows_lowerExp hBody.1
  have fitsAll : aBody.dataMax ≤ c.base.run.dataBytes :=
    Nat.le_trans (by simpa [afterEq] using sel.growsOut.size) ok.before.fits
  have workAll : aBody.work ≤ c.base.run.work :=
    Nat.le_trans (by simpa [afterEq] using sel.growsOut.work) ok.before.workFits
  have invA :=
    ((ok.freshL.trans (sel.freshT.mono ok.growsTag.slots)).inv ok.before.inv.tick).realloc
      (ok.before.inv.tick.allocated.grow gM₀)
  obtain ⟨fstH, reachH, hLet⟩ :=
    letHome (c := ⟨c.base.run, c.base.low.scope, sel.allocIn, c.base.state.tick, sel.fstTests⟩) invA
      ⟨nv, hPair.1, hPair.2, aHome⟩
      (homeShape
        ⟨c.base.low.scope.width, c.pty, sel.allocIn, aHome0, aHome, vhome, hPair.1, hPair.2⟩ hHome.1
        hDest.1)
      (Nat.le_trans (growsBind.trans growsBody).size fitsAll)
  obtain ⟨fstR, reachB, bracketReady⟩ :=
    matchEnum_bind_bracket ok
      ⟨vhome, hPair.2, aHome, bindCode, aBind, fstH, hLet.fresh, hLet.home, by
        simpa [ok.before.inv.scopeWidth] using hBind.1, growsHome,
        ⟨(hLet.fresh.inv invA).realloc (invA.allocated.grow growsHome), hLet.home.dest,
          Nat.le_trans (growsBind.trans growsBody).size fitsAll⟩,
        Nat.le_trans growsBody.size fitsAll, Nat.le_trans growsBody.work workAll⟩
  obtain ⟨fuelBody, fin⟩ :=
    matchEnum_arm_body (b := ⟨c, aBind, aBody, vhome, bodyCode, fstR, sel.allocIn.dataTop⟩) ok
      hBody.1
      (by
        rw [← afterEq]
        exact sel.growsOut)
      bracketReady
  refine ⟨_, ?_, fin⟩
  rw [← codeEq]
  exact Ends.seqs_cons reachH (Ends.seqs_cons reachB ⟨fin.fueled, fuelBody, rfl⟩)

/-- Chain-position readiness invariant carried across `TagChain.ends` for `matchEnum`. This is
proof-only evidence. -/
private structure MatchChainReady {width : Width} (c : MatchCtx width)
    (p : ChainAt width.bits Nat) : Prop where
  /-- tag slot holds `c.tag` and fits a machine word -/
  chain : ChainReady p.before p.fst (.slot c.afterPlace.nextSlot) [] c.tag
  /-- current arm cursor has not passed the scrutinee's tag -/
  leTag : p.cursor ≤ c.tag
  /-- the target arm lies at offset `c.tag - p.cursor` in `p.arms` -/
  armAtTag : armAt p.arms (c.tag - p.cursor) = some c.arm
  /-- allocator grows from the tag load to `p.before` -/
  grows : Alloc.Grows c.tagAlloc p.before
  /-- only temporaries above `c.tagAlloc` changed since the tag load -/
  fresh : OnlyFresh c.tagAlloc c.fstTag p.fst

/-- Context for one multi-arm step of `lowerArms` during `TagChain.ends`. This is data. -/
private structure MatchChainStepCtx (width : Width) where
  /-- enclosing match context -/
  c : MatchCtx width
  /-- first remaining arm -/
  arm : Exp
  /-- second remaining arm -/
  arm' : Exp
  /-- remaining tail arms after `arm'` -/
  rest' : ExpList
  /-- active chain position -/
  p : ChainAt width.bits Nat

/-- One cons step of `lowerArms` with at least two remaining arms dispatches either the matching
arm or the inductive tail handler. -/
private theorem matchEnum_chain_step {width : Width} {s : MatchChainStepCtx width} (ok : s.c.Ok)
    (hL :
      lowerArms s.c.base.low.scope s.c.payloads (.cons s.arm (.cons s.arm' s.rest')) s.p.cursor
          (.slot s.c.afterPlace.nextSlot) s.c.paySrc s.c.base.low.dest s.p.before =
        .ok (s.p.code, s.c.base.low.after))
    (hR : MatchChainReady s.c { s.p with arms := .cons s.arm (.cons s.arm' s.rest') })
    (ih :
      ∀ (cur' : Nat) (mNext : Alloc) (elseCode : Flat.Stmt) (fst₁ : Flat.State width.bits),
        lowerArms s.c.base.low.scope s.c.payloads (.cons s.arm' s.rest') cur'
              (.slot s.c.afterPlace.nextSlot) s.c.paySrc s.c.base.low.dest mNext =
            .ok (elseCode, s.c.base.low.after) →
          MatchChainReady s.c ⟨cur', .cons s.arm' s.rest', mNext, s.p.after, elseCode, fst₁⟩ →
          ∃ o, Ends s.c.base.run.flat elseCode fst₁ o ∧ s.c.finish o) :
    ∃ o, Ends s.c.base.run.flat s.p.code s.p.fst o ∧ s.c.finish o := by
  have hChain := hR.chain
  have hLe := hR.leTag
  have hArmAt := hR.armAtTag
  have hGrowsP := hR.grows
  have hFreshP := hR.fresh
  dsimp only at hChain hLe hArmAt hGrowsP hFreshP
  cases hk : s.c.payloads.get? s.p.cursor with
  | none => simp [lowerArms, hk, M.bind_ok] at hL
  | some pty =>
    obtain ⟨_, _, h0⟩ := simBind_ok (by simpa only [lowerArms, hk] using hL)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h0.1
    obtain ⟨armCode, a₁, hArmStep⟩ := simBind_ok h0.2
    obtain ⟨_, _, hTcStep⟩ := simBind_ok (by simpa only [testEq] using hArmStep.2)
    have hTcPure := simFresh_bind_ok hTcStep.1
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hTcPure
    obtain ⟨others, _, hOthersStep⟩ := simBind_ok hTcStep.2
    obtain ⟨hCodeEq, rfl⟩ := M.pure_ok.1 hOthersStep.2
    have single :
      lowerArms s.c.base.low.scope s.c.payloads (.cons s.arm .nil) s.p.cursor
          (.slot s.c.afterPlace.nextSlot) s.c.paySrc s.c.base.low.dest s.p.before =
        .ok (armCode, a₁) := by
      simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using hArmStep.1
    have gArm :=
      lowerArms_grows (.cons s.arm .nil) s.c.base.low.scope s.c.payloads s.p.cursor
        (.slot s.c.afterPlace.nextSlot) s.c.paySrc s.c.base.low.dest s.p.before armCode a₁ single
    have gOthers :=
      lowerArms_grows (.cons s.arm' s.rest') s.c.base.low.scope s.c.payloads (s.p.cursor + 1)
        (.slot s.c.afterPlace.nextSlot) s.c.paySrc s.c.base.low.dest _ others s.c.base.low.after
        hOthersStep.1
    have grows₁ := gArm.trans (Alloc.Grows.bump a₁ 1)
    rw [← hCodeEq]
    refine
      hChain.test
        ⟨s.c.base.run.flat, s.p.before, s.p.fst, .slot s.c.afterPlace.nextSlot, [], s.c.tag,
          s.p.cursor, a₁.nextSlot, armCode, others, _⟩
        ⟨gArm.slots, Nat.lt_of_le_of_lt hLe hChain.small, fun fst₁ fresh₁ word => ?_⟩
    by_cases same : s.c.tag = s.p.cursor
    · obtain hArmEq : s.arm = s.c.arm := by simpa [same, armAt] using hArmAt
      simp only [same, ↓reduceIte]
      exact
        matchEnum_arm_sim ok
          ⟨s.p.before, a₁, armCode, fst₁, by rwa [same, ← hArmEq], hGrowsP,
            (Alloc.Grows.bump a₁ 1).trans gOthers, hFreshP.trans (fresh₁.mono hGrowsP.slots)⟩
    · simp only [same, ↓reduceIte]
      exact
        ih (s.p.cursor + 1) { a₁ with nextSlot := a₁.nextSlot + 1 } others fst₁ hOthersStep.1
          ⟨⟨hChain.w_pos, word, fun j h => Nat.lt_of_lt_of_le (hChain.below j h) grows₁.slots,
              hChain.small, by simp⟩,
            Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hLe (Ne.symm same)), by
            simpa [show s.c.tag - s.p.cursor = s.c.tag - (s.p.cursor + 1) + 1 by omega, armAt] using
              hArmAt,
            hGrowsP.trans grows₁, hFreshP.trans (fresh₁.mono hGrowsP.slots)⟩

/-- Instantiates `TagChain.ends` from `LowerSimSwitch` for the lowered enum arm chain `lowerArms`
and dispatches the matching arm via `matchEnum_arm_sim`. -/
private theorem matchEnum_chain_ends {width : Width} {c : MatchCtx width} (ok : c.Ok)
    (chainOk :
      lowerArms c.base.low.scope c.payloads c.arms 0 (.slot c.afterPlace.nextSlot) c.paySrc
          c.base.low.dest c.tagAlloc =
        .ok (c.chain, c.base.low.after))
    (tagWord :
      (Flat.Operand.slot c.afterPlace.nextSlot).eval c.fstTag.frame =
        BitVec.ofNat width.bits c.tag) :
    ∃ o, Ends c.base.run.flat c.chain c.fstTag o ∧ c.finish o :=
  ({      ctx := c.base.run.flat, goal := c.finish
          lowers := fun p =>
            lowerArms c.base.low.scope c.payloads p.arms p.cursor (.slot c.afterPlace.nextSlot)
                c.paySrc c.base.low.dest p.before =
              .ok (p.code, c.base.low.after)
          ready := MatchChainReady c
          onNil := fun hNil hL _ => by simp [hNil, lowerArms] at hL
          onCons := fun {arm rest p} hCons hL hR ih => by
            cases rest with
            | nil =>
              have hLe := hR.leTag
              have hArmAt := hR.armAtTag
              rw [hCons] at hL hArmAt
              have hEq : c.tag = p.cursor := by
                cases hSub : c.tag - p.cursor <;> simp [hSub, armAt] at hArmAt
                omega
              obtain rfl : arm = c.arm := by simpa [hEq, armAt] using hArmAt
              exact
                matchEnum_arm_sim ok
                  ⟨p.before, c.base.low.after, p.code, p.fst, by rwa [hEq], hR.grows,
                    Alloc.Grows.refl _, hR.fresh⟩
            | cons arm' rest' =>
              rw [hCons] at hL
              exact
                matchEnum_chain_step (s := ⟨c, arm, arm', rest', p⟩) ok hL (by rwa [← hCons]) ih } :
        TagChain width.bits Nat).ends ⟨0, c.arms, c.tagAlloc, c.base.low.after, c.chain, c.fstTag⟩
    chainOk
    ⟨⟨by cases width.valid <;> omega, tagWord, by simp, ok.enumInfo.small, by simp⟩, Nat.zero_le _,
      by simpa using ok.hat, Alloc.Grows.refl _, OnlyFresh.refl _ _⟩

/-- Loads the enum tag from `fst₁` into `afterPlace.nextSlot` and dispatches the lowered arm chain
via `matchEnum_chain_ends`. -/
private theorem matchEnum_dispatch {width : Width} {c : MatchCtx width} (ok : c.Ok)
    (tagBytes0 : c.tagW.bytes = c.base.low.scope.width.bytes)
    (chainOk :
      lowerArms c.base.low.scope c.payloads c.arms 0 (.slot c.afterPlace.nextSlot) c.paySrc
          c.base.low.dest c.tagAlloc =
        .ok (c.chain, c.base.low.after))
    (hTagEq :
      c.fstTag =
        { c.fstPlace with
          frame :=
            c.fstPlace.frame.set c.afterPlace.nextSlot
              (BitVec.ofNat width.bits (c.fstPlace.mem.readNat c.enumHome.addr c.tagW.bytes)) }) :
    ∃ o,
      Ends c.base.run.flat
          (seqs [.load c.afterPlace.nextSlot c.tagW (.slot c.addrSlot) c.addrOff, c.chain])
          c.fstPlace o ∧
        c.finish o := by
  have fits :=
    (Inv.pathValue (c :=
        ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state, c.base.flatState⟩)
        ok.before.inv ok.homeLookup).1
  have sizeGe := ok.enumInfo.sizeGe
  have wPos : 0 < width.bytes := by rcases width.valid with h | h <;> simp [Width.bytes, h]
  have tagBytes : c.tagW.bytes = width.bytes := by simpa [ok.before.inv.scopeWidth] using tagBytes0
  have hMem : c.fstPlace.mem = c.base.flatState.mem := by
    have := ok.freshL.mem
    rw [hTagEq] at this
    exact this
  have tagAt :
    effectiveAddr ((Flat.Operand.slot c.addrSlot).eval c.fstPlace.frame) c.addrOff =
      c.enumHome.addr := by
    have := ok.addrEq
    rw [Operand.eval_slot, effectiveAddr_of_fits wPos (by omega), ok.addrEq]
  have hLoad :
    Reaches c.base.run.flat (.load c.afterPlace.nextSlot c.tagW (.slot c.addrSlot) c.addrOff)
      c.fstPlace c.fstTag := by
    rw [hTagEq]
    exact
      Reaches.load (ctx := c.base.run.flat) (dst := c.afterPlace.nextSlot) (width := c.tagW) tagAt
        (by
          rw [tagBytes, hMem]
          simpa using
            readable_within
              (Inv.homeReadable (c :=
                ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
                  { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
                ok.before.inv.tick ok.homeLookup)
              (start := 0) (len := width.bytes) (by omega))
  have tagWord :
    (Flat.Operand.slot c.afterPlace.nextSlot).eval c.fstTag.frame =
      BitVec.ofNat width.bits c.tag := by
    rw [hTagEq]
    simp only [Operand.eval_slot, Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat, tagBytes,
      hMem]
    rw [ok.enumInfo.tagRead, Layout.bytesToNat_natBytes, Width.pow_bytes,
      Nat.mod_eq_of_lt ok.enumInfo.small]
  obtain ⟨o', ends, goal⟩ := matchEnum_chain_ends ok chainOk tagWord
  exact ⟨o', Ends.seqs_cons hLoad ends, goal⟩

/-- Unpacks type checking for `Exp.matchEnum scrut arms`. -/
private theorem matchEnum_typed_parts {chk : Checked} {scrut : Core.Place} {arms : ExpList}
    (typed : Check.typeOf chk.ctx (.matchEnum scrut arms) = .ok chk.ty) :
    ∃ payloads lin,
      Check.placeTy chk.ctx scrut = .ok (.enum payloads lin) ∧
        Check.armsTy chk.ctx payloads arms = .ok chk.ty := by
  obtain ⟨t, hTP⟩ := simExBind_ok (by simpa only [Check.typeOf] using typed)
  cases t with
  | enum payloads lin => exact ⟨payloads, lin, hTP⟩
  | _ => simp at hTP

/-- Extracts arm borrow checking from `Borrow.borrowExp` on `Exp.matchEnum scrut arms`. -/
private theorem matchEnum_borrow_arms {chk : Checked} {scrut : Core.Place} {arms : ExpList}
    {payloads : TyList} (hTP : ∃ lin, Check.placeTy chk.ctx scrut = .ok (.enum payloads lin))
    (borrowed :
      ∃ r, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter (.matchEnum scrut arms) = .ok r) :
    ∃ r, Borrow.borrowArms chk.ctx chk.loans chk.liveAfter payloads arms = .ok r := by
  obtain ⟨lin, hPlace⟩ := hTP
  obtain ⟨_, b⟩ := borrowed
  obtain ⟨_, hB1⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using b)
  obtain ⟨t', hB2⟩ := simExBind_ok hB1.2
  rw [hPlace, Except.ok.injEq] at hB2
  obtain ⟨rfl, hArms⟩ := hB2
  exact ⟨_, hArms⟩

/-- Positive byte size of a valid enum type at target width `width`. -/
private theorem enum_size_pos {width : Width} {ty₁ ty₂ : Ty} (hTy : ty₁ = ty₂)
    (hGe : width.bytes ≤ ty₁.size width) : 0 < ty₂.size width := by
  rw [← hTy]
  have wPos : 0 < width.bytes := by rcases width.valid with h | h <;> simp [Width.bytes, h]
  omega

/-- Inputs for unpacking a `matchEnum` evaluation. This is data. -/
private structure MatchEvalQuery where
  /-- Core execution context -/
  ctx : Core.Ctx
  /-- scrutinee place -/
  scrut : Core.Place
  /-- arm list -/
  arms : ExpList
  /-- Core state before the match -/
  st : State
  /-- overall Core outcome -/
  out : Outcome

/-- Unpacked result of evaluating `Exp.matchEnum q.scrut q.arms`. This is a mix of data and proof
obligations. -/
private structure MatchEnumEval (width : Width) (q : MatchEvalQuery) where
  /-- resolved path of the scrutinee -/
  path : Path
  /-- enum discriminant tag -/
  tag : Nat
  /-- enum payload value -/
  payload : Val
  /-- Core outcome of the selected arm -/
  outArm : Outcome
  /-- scrutinee place resolves to `path` -/
  resolved : q.scrut.resolve width q.st = some path
  /-- cell at `path` holds `.enum tag payload` -/
  got : q.st.get path = some (.enum tag payload)
  /-- arm `tag` evaluates to `outArm` -/
  evalArm : q.arms.evalArm q.ctx tag (q.st.tick.push payload) = some outArm
  /-- overall outcome is `outArm.pop` -/
  outEq : q.out = outArm.pop

/-- Unpacks a successful `Exp.matchEnum` evaluation into resolved path, enum tag and payload, and
selected arm outcome. -/
private theorem matchEnum_eval_ok {width : Width} (q : MatchEvalQuery)
    (hWidth : q.ctx.width = width)
    (eval : (Exp.matchEnum q.scrut q.arms).eval q.ctx q.st = some q.out) :
    Nonempty (MatchEnumEval width q) := by
  simp only [Exp.eval, hWidth] at eval
  cases hres : q.scrut.resolve width q.st with
  | none => simp [hres] at eval
  | some path =>
    cases hget : q.st.get path with
    | none => simp [hres, hget] at eval
    | some v =>
      cases v <;> simp only [hres, hget, reduceCtorEq, Option.map_eq_some_iff] at eval
      obtain ⟨outArm, hArm, hOut⟩ := eval
      exact ⟨⟨path, _, _, outArm, hres, hget, hArm, hOut.symm⟩⟩

/-- A `match` on an enum simulates when its arms do. The scrutinee's code leaves the address of
its home, from which the tag is loaded; `matchEnum_dispatch` loads the tag and runs `TagChain.ends`
to reach the matching arm, which copies the payload into a fresh home and runs via
`ScopeBracket.run`. -/
public theorem matchEnum_sim (width : Width) {scrut : Core.Place} {arms : ExpList}
    (simArms : ArmsSim width arms) : ExpSim width (.matchEnum scrut arms) := by
  intro run low chk st fst out before eval
  obtain ⟨r, afterPlace, hR⟩ := simBind_ok (by simpa only [lowerExp_matchEnum] using before.lowered)
  have rest := hR.2
  cases hTy : r.ty with
  | enum payloads lin =>
    cases hLoc : r.loc with
    | mem addrSlot addrOff =>
      rw [hTy, hLoc] at rest
      obtain ⟨tagW, _, hTag⟩ := simBind_ok (simFresh_bind_ok rest)
      obtain ⟨tagBytes0, rfl⟩ := accessOf_ok hTag.1
      obtain ⟨chain, _, hChain⟩ := simBind_ok hTag.2
      obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hChain.2
      obtain ⟨payloads', hTyped'⟩ := matchEnum_typed_parts before.typed
      obtain ⟨lin', hTP, armsTyOk⟩ := hTyped'
      obtain ⟨me⟩ :=
        matchEnum_eval_ok ⟨run.core, scrut, arms, st, out⟩ before.inv.runOk.coreWidth eval
      obtain ⟨arm, hat, evalA⟩ := evalArm_some me.evalArm
      have hPlace :=
        Before.placeFound (c := ⟨run, low, chk, .matchEnum scrut arms, st, fst⟩) (q :=
          ⟨scrut, r, afterPlace, .enum payloads' lin', me.path⟩) before
          ⟨hR.1, hTP, by simpa [before.inv.runOk.coreWidth] using me.resolved⟩
      dsimp only at hPlace
      obtain ⟨fst₁, found⟩ := hPlace.found
      obtain ⟨rfl, rfl⟩ := Ty.enum.inj (hTy.symm.trans hPlace.ty)
      obtain ⟨enumHome, homeLookup, hAtRest⟩ := by simpa only [hLoc, hTy] using found.at_
      obtain ⟨pty, payBytes, enumInfo⟩ :=
        Inv.enumAtInfo ⟨low.before, st, fst, me.path, enumHome, payloads, lin, me.tag, me.payload⟩
          ⟨before.inv, homeLookup, hAtRest.1, me.got⟩
      have g₁ := grows_resolvePlace low.scope scrut low.before r afterPlace hR.1
      have aBelow : addrSlot < afterPlace.nextSlot := by
        simpa [hLoc, locSlots] using (found.below addrSlot (by simp [hLoc, locSlots])).1
      have soundAll := before.sound
      rw [Borrow.NoAlias.visits.eq_def] at soundAll
      simp only [before.inv.runOk.coreWidth, me.resolved, me.got] at soundAll
      let mc : MatchCtx width :=
        ⟨⟨run, low, chk, st, fst⟩, fst₁,
          { fst₁ with
            frame :=
              fst₁.frame.set afterPlace.nextSlot
                (BitVec.ofNat width.bits (fst₁.mem.readNat enumHome.addr tagW.bytes)) },
          scrut, me.path, enumHome, payloads, me.tag, me.payload, pty, payBytes, arms, arm,
          me.outArm, addrSlot, addrOff, afterPlace, tagW, chain⟩
      obtain ⟨o', ends, goal⟩ :=
        matchEnum_dispatch (c := mc)
          ⟨before, simArms, armsTyOk, matchEnum_borrow_arms ⟨lin, hTP⟩ before.borrowed, by
            simpa only [mc, ← me.outEq] using eval, hat, evalA, fun v m =>
            soundAll v (List.mem_cons_of_mem _ (by simpa [(armAt_some hat).visit] using m)),
            g₁.trans (Alloc.Grows.bump _ 1), aBelow, homeLookup,
            hAtRest.2.1 (enum_size_pos hAtRest.1 enumInfo.sizeGe), by
            simp [mc, Frame.set_slots, Nat.ne_of_lt aBelow],
            found.fresh.trans (OnlyFresh.set (alloc := low.before) g₁.slots _), enumInfo⟩
          tagBytes0 (by simpa only [mc, before.inv.scopeWidth] using hChain.1) rfl
      obtain ⟨-, fuel, exec⟩ : Ends run.flat low.code fst o' := by
        simpa only [← codeEq] using
          Ends.seqs_cons (Reaches.tick fst 1) (Ends.seqs_cons found.reach ends)
      exact ⟨fuel, by simpa only [MatchCtx.finish, mc, exec, ← me.outEq] using goal⟩
    | _ => exact (M.refuse_ok.1 (by simpa only [hTy, hLoc] using rest)).elim
  | _ => cases hLoc : r.loc <;> exact (M.refuse_ok.1 (by simpa only [hTy, hLoc] using rest)).elim

end Millipede.Lower.Sim
