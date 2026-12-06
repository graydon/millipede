module

public import Millipede.Compile.LowerSimPlace
public import Millipede.Compile.LowerSimLet
public import Millipede.Compile.LowerSimSwitch

/-!
# The simulation of a `match` on an enum

`matchEnum_sim` proves that a `match` on an enum simulates when its arms do. Its code resolves
the scrutinee's place by `resolvePlace_found`, loads the tag word from the start of the enum's
bytes, and runs the chain of tests that `lowerArms` writes, one per arm but the last, which
`arms_ends` follows to the arm of the tag. That arm binds a copy of the payload, which
`Inv.enumAt` finds at the payload's offset in the enum's bytes, in a new home as a `let` binds its
value, by `letHome` and `Inv.push`, and `Finish.leaveLet` drops it again after the arm's body.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## The enum's bytes -/

/-- The payload of constructor `tag` is encoded as the payload type of that constructor. -/
theorem encodeAtIn_some {width : Width} {homeOf : Path → Option PathHome} :
    ∀ {payloads : TyList} {tag : Nat} {v : Val} {b : List UInt8},
      TyList.encodeAtIn width homeOf payloads tag v = some b →
      ∃ pty, payloads.get? tag = some pty ∧ Ty.encodeIn width homeOf pty v = some b
  | .nil, _, _, _, h => by simp [TyList.encodeAtIn] at h
  | .cons _ _, 0, _, _, h => ⟨_, rfl, h⟩
  | .cons _ ts, k + 1, _, _, h => encodeAtIn_some (payloads := ts) (tag := k) h

/-- An enum value at a path's home holds its tag in the first word and its payload, encoded as
its constructor's payload type, at the payload's offset, inside the home's readable bytes. -/
theorem Inv.enumAt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {home : PathHome} {payloads : TyList} {lin : Bool} {tag : Nat} {payload : Val}
    (hh : homeIn run scope path = some home) (hty : home.ty = .enum payloads lin)
    (get : st.get path = some (.enum tag payload)) :
    tag < 2 ^ width.bits ∧ width.bytes ≤ home.ty.size width ∧
      fst.mem.readBytes home.addr width.bytes = Memory.natBytes tag width.bytes ∧
      ∃ pty pb, payloads.get? tag = some pty ∧
        Ty.encodeIn width (homeIn run scope) pty payload = some pb ∧
        Layout.payloadOffset width (payloads.shapes width) + pb.length ≤ home.ty.size width ∧
        let at_ := home.addr + Layout.payloadOffset width (payloads.shapes width)
        fst.mem.readBytes at_ pb.length = pb ∧ fst.mem.readable at_ pb.length = true := by
  obtain ⟨fits, v, get', bytes, enc, read⟩ := inv.pathValue hh
  rw [get, Option.some.injEq] at get'
  subst get'
  have len := Ty.encodeIn_length width _ _ _ _ enc
  have readable := inv.homeReadable hh
  simp only [hty] at enc len fits readable
  simp only [Ty.encodeIn] at enc
  split at enc
  · next small =>
    obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.1 enc
    obtain ⟨pty, hget, penc⟩ := encodeAtIn_some hpb
    have off := Layout.roundUp_ge width.bytes _ (Layout.maxAlign_pos (payloads.shapes width))
    simp only [Layout.enumBytes] at read
    simp only [Layout.enumBytes, Layout.payloadOffset, List.length_append, Memory.natBytes_length,
      Layout.zeros_length] at len off
    have tagRead := readBytes_part (pre := []) (part := Memory.natBytes tag width.bytes)
      (post := Layout.zeros (Layout.payloadOffset width (payloads.shapes width) - width.bytes) ++
        pb ++ Layout.zeros ((Layout.enumShape width (payloads.shapes width)).size -
          Layout.payloadOffset width (payloads.shapes width) - pb.length))
      (by simpa [List.append_assoc] using read)
    have payRead := readBytes_part read
    simp only [List.length_append, Memory.natBytes_length, Layout.zeros_length, List.length_nil,
      Nat.add_zero] at tagRead payRead
    refine ⟨small, by rw [hty]; omega, by simpa using tagRead, pty, pb, hget, penc,
      by rw [hty]; simp only [Layout.payloadOffset]; omega, ?_, ?_⟩
    · simpa [Layout.payloadOffset, show width.bytes + (Layout.roundUp width.bytes
        (Layout.maxAlign (payloads.shapes width)) - width.bytes) = Layout.roundUp width.bytes
        (Layout.maxAlign (payloads.shapes width)) by omega] using payRead
    · simpa [Nat.add_sub_cancel' (Nat.le_refl _), Layout.payloadOffset, Nat.add_comm] using
        readable_within readable (start := Layout.roundUp width.bytes
          (Layout.maxAlign (payloads.shapes width))) (len := pb.length) (by omega)
  · simp at enc

/-! ## The chain of tests -/

/-- Arm `k` of a list that Core runs is there. -/
theorem evalArm_some {ctx : Core.Ctx} : ∀ {arms : ExpList} {k : Nat} {st : State} {out : Outcome},
    arms.evalArm ctx k st = some out → ∃ arm, armAt arms k = some arm ∧ arm.eval ctx st = some out
  | .nil, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons _ _, 0, _, _, h => ⟨_, rfl, h⟩
  | .cons _ rest, k + 1, _, _, h => evalArm_some (arms := rest) (k := k) h

/-- Each arm of a `match` on an enum has, in the context with its payload, a type that is the
arms' whenever it is some type. -/
theorem armsTy_at {ctx : Check.Ctx} : ∀ {payloads : TyList} {arms : ExpList} {ty : Option Ty}
    {k : Nat} {arm : Exp} {pty : Ty}, Check.armsTy ctx payloads arms = .ok ty →
    armAt arms k = some arm → payloads.get? k = some pty →
    ∃ tk, Check.typeOf (ctx.push pty .payload) arm = .ok tk ∧ ∀ t, tk = some t → ty = some t
  | .cons t ts, .cons a rest, ty, k, arm, pty, h, at_, hk => by
    cases k with
    | zero =>
      simp only [armAt, TyList.get?, Option.some.injEq] at at_ hk; subst at_ hk
      cases ts <;> cases rest <;> simp only [Check.armsTy, except_bind_ok] at h
      all_goals first
        | exact ⟨ty, h, fun _ h => h⟩
        | (obtain ⟨ta, ha, _, -, joined⟩ := h; exact ⟨ta, ha, (join_some joined).1⟩)
    | succ k =>
      cases rest with
      | nil => simp [armAt] at at_
      | cons a' rest =>
      simp only [Check.armsTy, except_bind_ok] at h
      obtain ⟨_, -, tr, hr, joined⟩ := h
      obtain ⟨tk, typed, same⟩ := armsTy_at hr (by simpa [armAt] using at_) (by simpa [TyList.get?] using hk)
      exact ⟨tk, typed, fun t ht => (join_some joined).2 t (same t ht)⟩
  | .nil, _, _, _, _, _, _, _, hk => by simp [TyList.get?] at hk
  | .cons _ _, .nil, _, _, _, _, _, at_, _ => by simp [armAt] at at_

/-- Each arm of a `match` on an enum passes the borrow checker, in the context with its payload,
when the arms do. -/
theorem borrowArms_at {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {pty : Ty}
      {r : List Borrow.Target}, Borrow.borrowArms ctx loans live payloads arms = .ok r →
    armAt arms k = some arm → payloads.get? k = some pty →
    ∃ r', Borrow.borrowExp (ctx.push pty .payload) loans live arm = .ok r'
  | .cons t ts, .cons a rest, k, arm, pty, r, h, at_, hk => by
    simp only [Borrow.borrowArms, except_bind_ok] at h
    obtain ⟨ra, ha, -, -, rr, hr, -⟩ := h
    cases k with
    | zero =>
      simp only [armAt, TyList.get?, Option.some.injEq] at at_ hk; subst at_ hk; exact ⟨ra, ha⟩
    | succ k => exact borrowArms_at hr at_ hk
  | .nil, _, _, _, _, _, _, _, hk => by simp [TyList.get?] at hk
  | .cons _ _, .nil, _, _, _, _, _, at_, _ => by simp [armAt] at at_

/-- New storage from a later allocation state is new from an earlier one. -/
theorem FreshHome.mono {width : Width} {run : Run width} {a b c : Alloc} {nv : Var}
    (h : FreshHome run b c nv) (grows : Alloc.Grows a b) : FreshHome run a c nv :=
  ⟨grows.trans h.grows, h.fits, fun n hn => ⟨Nat.le_trans grows.slots (h.slots n hn).1,
    (h.slots n hn).2⟩, fun off hh => ⟨Nat.le_trans grows.top (h.bytes off hh).1, (h.bytes off hh).2⟩⟩

variable {w : Nat} {ctx : Flat.Ctx w}

/-- The chain of tests that `lowerArms` writes from constructor `k` on runs the arm of the tag
`n`, as the chain of that one arm, from a state that differs from the chain's first only in
temporaries. -/
theorem arms_ends {scope : Scope} {payloads : TyList} {op : Flat.Operand} {payload : Src}
    {dest : Dest} {G : Flat.Outcome w → Prop} {n : Nat} :
    ∀ (arms : ExpList) (k : Nat) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State w),
      lowerArms scope payloads arms k op payload dest m = .ok (code, m') →
      ChainReady m fst op [] n → k ≤ n → (armAt arms (n - k)).isSome →
      (∀ arm m₀ m₀' armCode, armAt arms (n - k) = some arm →
        lowerArms scope payloads (.cons arm .nil) n op payload dest m₀ = .ok (armCode, m₀') →
        Alloc.Grows m m₀ → Alloc.Grows m₀' m' → ∀ fst', OnlyFresh m fst fst' →
        ∃ o, Ends ctx armCode fst' o ∧ G o) →
      ∃ o, Ends ctx code fst o ∧ G o
  | .nil, _, _, _, _, _, lowered, _, _, _, _ => by simp [lowerArms] at lowered
  | .cons arm rest, k, m, m', code, fst, lowered, ready, le, hsome, armOk => by
    have ih := arms_ends (G := G) (n := n) (scope := scope) (payloads := payloads)
      (op := op) (payload := payload) (dest := dest) rest (k + 1)
    have whole := lowered
    cases hk : payloads.get? k with
    | none => simp [lowerArms, hk, M.bind_ok] at lowered
    | some pty =>
    simp only [lowerArms, hk, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨_, _, ⟨rfl, rfl⟩, armCode, a₁, armLow, rest'⟩ := lowered
    cases rest with
    | nil =>
      obtain rfl : n = k := by
        have : n - k = 0 := by cases h : n - k <;> simp_all [armAt]
        omega
      exact armOk arm m m' code (by simp [armAt]) whole (Alloc.Grows.refl _)
        (Alloc.Grows.refl _) fst (OnlyFresh.refl _ _)
    | cons arm' rest =>
    obtain ⟨bits, word, below, small, -⟩ := ready
    subst bits
    simp only [testEq, M.bind_ok, freshSlot_ok, M.pure_ok] at rest'
    obtain ⟨⟨tc, test⟩, a₂, ⟨t, a₃, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, others, a₄, othersOk, rfl, rfl⟩ :=
      rest'
    have single : lowerArms scope payloads (.cons arm .nil) k op payload dest m =
        .ok (armCode, a₁) := by
      simp only [lowerArms, hk, M.bind_ok, M.pure_ok]; exact ⟨_, _, ⟨rfl, rfl⟩, _, _, armLow, rfl, rfl⟩
    have gArm : Alloc.Grows m a₁ := lowerArms_grows _ _ _ _ _ _ _ _ _ _ single
    have gOthers := lowerArms_grows _ _ _ _ _ _ _ _ _ _ othersOk
    let fst₁ : Flat.State 64 := { fst with frame := (fst.frame.set a₁.nextSlot
      (Flat.BinOp.eval .eq (op.eval fst.frame) (BitVec.ofNat 64 k))) }
    have fresh₁ : OnlyFresh m fst fst₁ := OnlyFresh.set gArm.slots _
    have tested : Reaches ctx (.bin a₁.nextSlot .eq op (.imm k)) fst fst₁ := Reaches.bin _ _ _ _ _
    have kSmall : k < 2 ^ 64 := by omega
    by_cases same : n = k
    · subst same
      obtain ⟨o, ends, goal⟩ := armOk arm m a₁ armCode (by simp [armAt]) single
        (Alloc.Grows.refl _) ((by constructor <;> simp <;> omega : Alloc.Grows a₁ _).trans gOthers)
        fst₁ fresh₁
      exact ⟨o, Ends.seq_normal tested (Ends.ite_true (by simp [fst₁, Flat.BinOp.eval, word])
        ends), goal⟩
    · have zero : (Flat.Operand.slot a₁.nextSlot).eval fst₁.frame = 0 := by
        simp only [fst₁, Operand.eval_slot, Frame.set_slots, ↓reduceIte, Flat.BinOp.eval, word]
        exact ite_eq_right_iff.2 fun h => absurd ((ofNat_eq_iff n k small kSmall).1 h) same
      have grows₁ : Alloc.Grows m { a₁ with nextSlot := a₁.nextSlot + 1 } :=
        gArm.trans (by constructor <;> simp <;> omega)
      obtain ⟨o, ends, goal⟩ := ih _ _ others fst₁ othersOk
        { bits := rfl, small, casesSmall := by simp
          word := by
            cases op with
            | imm _ => exact word
            | slot j =>
              have : j ≠ a₁.nextSlot := by have := below j rfl; have := gArm.slots; omega
              simpa [fst₁, this] using word
          below := fun j h => Nat.lt_of_lt_of_le (below j h) grows₁.slots }
        (by omega) (by rw [show n - k = n - (k + 1) + 1 by omega] at hsome; simpa [armAt] using hsome)
        (fun arm₀ m₀ m₀' code' at_ low g₀ g₁ fst' fresh => armOk arm₀ m₀ m₀' code'
          (by rw [show n - k = n - (k + 1) + 1 by omega]; simpa [armAt] using at_) low
          (grows₁.trans g₀) g₁ fst' (fresh₁.trans (fresh.mono grows₁.slots)))
      exact ⟨o, Ends.seq_normal tested (Ends.ite_false zero ends), goal⟩

/-! ## The `match` -/

/-- A `match` on an enum simulates when its arms do. The scrutinee's code leaves the address of
its home, from which the tag is loaded; `arms_ends` follows the chain of tests to the arm of the
tag, which copies the payload from its offset into a new home as a `let` binds its value, binds it
by `Inv.push`, runs the arm's body, and drops the payload by `Finish.leaveLet`. -/
theorem matchEnum_sim (width : Width) {scrut : Core.Place} {arms : ExpList}
    (simArms : ArmsSim width arms) : ExpSim width (.matchEnum scrut arms) := by
  intro run low chk target st fst out before eval
  have bits := before.inv.runOk.bits
  have sw := before.inv.scopeWidth
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok] at lowered
  obtain ⟨r, m₁, rOk, rest⟩ := lowered
  have typed := before.typed
  simp only [Check.typeOf, except_bind_ok] at typed
  obtain ⟨t, typedP, armsTyOk⟩ := typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨_, -, t', typedP', borrowedArms⟩ := borrowed
  rw [typedP', Except.ok.injEq] at typedP
  subst typedP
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
  have at_ := armAt_some hat
  have invT := before.inv.tick 1
  obtain ⟨rfl, ⟨fst₁, found⟩, -⟩ := resolvePlace_found invT before.agrees scrut
    ⟨rOk, typedP', by rw [sw]; exact (Core.Place.resolve_addSteps _ st 1 scrut).trans hres⟩
  have g₁ := grows_resolvePlace _ _ _ _ _ rOk
  rcases r with ⟨code, loc, rty⟩
  simp only at rest found armsTyOk borrowedArms
  cases rty <;> cases loc <;> simp only [M.refuse_ok] at rest
  rename_i payloads lin a o
  simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest armsTyOk borrowedArms
  obtain ⟨_, _, ⟨rfl, rfl⟩, tagW, _, tagOk, chain, _, chainOk, lowCode, rfl⟩ := rest
  obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk
  rw [sw] at chainOk tagBytes
  obtain ⟨eh, hh, homeTy, addr, -, -⟩ := found.at_
  simp only at homeTy addr
  obtain ⟨small, sizeGe, tagRead, pty, pb, hk, penc, payIn, payRead, payReadable⟩ :=
    invT.enumAt hh homeTy hget
  have fits := (invT.pathValue hh).1
  have b8 : width.bytes = 8 := by simp [Width.bytes, bits]
  have sizeE := sizeGe
  rw [homeTy] at payIn fits sizeE
  have addrEq := addr (by rw [← homeTy]; omega)
  have aBelow : a < m₁.nextSlot := (found.below a (by simp [locSlots])).1
  -- the tag word is loaded into a fresh slot
  have tagAt : effectiveAddr ((Flat.Operand.slot a).eval fst₁.frame) o = eh.addr := by
    rw [Operand.eval_slot, effectiveAddr_of_fits (size := 8) (by omega) (by omega), addrEq]
  have load := Reaches.load (ctx := run.flat) (dst := m₁.nextSlot) (width := tagW) tagAt
    (by rw [tagBytes, found.fresh.mem]
        simpa using readable_within (invT.homeReadable hh) (start := 0) (len := width.bytes)
          (by omega))
  have tagWord : (Flat.Operand.slot m₁.nextSlot).eval
      ({ fst₁ with frame := (fst₁.frame.set m₁.nextSlot
        (BitVec.ofNat width.bits (fst₁.mem.readNat eh.addr tagW.bytes))) } :
        Flat.State width.bits).frame = BitVec.ofNat width.bits tag := by
    simp only [Operand.eval_slot, Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat,
      tagBytes, found.fresh.mem]
    rw [tagRead, Layout.bytesToNat_natBytes, Width.pow_bytes, Nat.mod_eq_of_lt small]
  have freshL := found.fresh.trans (OnlyFresh.set (alloc := low.before) g₁.slots
    (BitVec.ofNat width.bits (fst₁.mem.readNat eh.addr tagW.bytes)))
  -- the arm of the tag
  have gM : Alloc.Grows low.before { m₁ with nextSlot := m₁.nextSlot + 1 } :=
    g₁.trans (by constructor <;> simp <;> omega)
  obtain ⟨o', ends, goal⟩ := arms_ends (ctx := run.flat)
    (G := fun o => Finish run low.scope low.before chk.ty low.dest target fst outArm.pop o)
    arms 0 _ _ chain _ chainOk
    { bits, word := tagWord, below := by simp
      small := by simpa [bits] using small, casesSmall := by simp }
    (Nat.zero_le _) (by simp [hat])
    (fun arm₀ m₀ m₀' armCode hat₀ lowA g₀ g₁' fst' freshT => by
      simp only [Nat.sub_zero, hat, Option.some.injEq] at hat₀
      subst hat₀
      simp only [lowerArms, hk, M.bind_ok, M.pure_ok] at lowA
      obtain ⟨_, _, ⟨rfl, rfl⟩, armCode', aW, withinOk, rfl, rfl⟩ := lowA
      obtain ⟨aIn, inner, rfl⟩ := withinScope_ok withinOk
      simp only [M.bind_ok] at inner
      obtain ⟨vhome, _, homeOk, ⟨hc, hd⟩, aHome, destOk, bind, aBind, bindOk, bodyCode, aBody,
        bodyOk, pureOk⟩ := inner
      obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 pureOk
      let nv : Var := ⟨pty, vhome, false⟩
      have gM₀ := gM.trans g₀
      have growsHome := (grows_homeFor _ _ _ _ _ _ homeOk).trans (grows_homeDest _ _ _ _ _ destOk)
      have growsBind := grows_copy _ _ _ _ _ _ _ bindOk
      have growsBody := lowerExp_grows _ _ _ _ _ _ bodyOk
      have fitsAll : aBody.dataMax ≤ run.dataBytes := Nat.le_trans g₁'.size before.fits
      have freshA := freshL.trans (freshT.mono gM.slots)
      have invA := (freshA.inv invT).realloc (invT.allocated.grow gM₀)
      obtain ⟨fstH, reachH, freshH, home⟩ := letHome invA (nv := nv) (homeShape homeOk destOk)
        (Nat.le_trans (growsBind.trans growsBody).size fitsAll)
      have invH := (freshH.inv invA).realloc (invA.allocated.grow growsHome)
      have readyH : StoreReady run low.scope aHome st.tick fstH pty hd .fresh :=
        ⟨invH, home.dest, Nat.le_trans (growsBind.trans growsBody).size fitsAll⟩
      -- the payload is copied from its offset into the home
      have aSame : fstH.frame.slots a = fst₁.frame.slots a := by
        rw [freshH.slots a (Nat.lt_of_lt_of_le (show a < m₁.nextSlot + 1 by omega) g₀.slots),
          freshT.slots a (show a < m₁.nextSlot + 1 by omega)]
        simp [Frame.set_slots, show a ≠ m₁.nextSlot by omega]
      have memH : fstH.mem = fst.mem := by rw [freshH.mem, freshA.mem]
      have srcAt : (fstH.frame.slots a).toNat + (o + Layout.payloadOffset width
          (payloads.shapes width)) = eh.addr + Layout.payloadOffset width
          (payloads.shapes width) := by rw [aSame, ← addrEq]; omega
      rw [sw] at bindOk
      obtain ⟨fstB, reachB, stored⟩ := copy_stored (ctx := run.flat) (v := payload) (ty := pty)
        (src := .mem a (o + Layout.payloadOffset width (payloads.shapes width))) (dest := hd)
        { bits, grows := Nat.le_refl _, fits := home.dest.fits
          holds := ⟨pb, penc, fun _ => by rw [srcAt]; omega, by rw [srcAt, memH]; exact payReadable,
            by rw [srcAt, memH]; exact payRead⟩
          srcBelow := fun n hn => by
            simp only [srcSlots, List.mem_singleton] at hn; subst hn
            exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (show n < m₁.nextSlot + 1 by omega)
              g₀.slots) growsHome.slots
          destBelow := home.dest.reads
          room := fun b p h pos => by subst h; exact DestOk.room readyH pos
          pairApart := fun _ _ h => nomatch h
          memApart := fun t o'' b p hs hd' => by
            cases hs; subst hd'
            rw [srcAt]
            rcases Nat.eq_zero_or_pos (pty.size width) with zero | pos
            · omega
            have eff := effectiveAddr_ofNat (home.dest.noWrap b p rfl pos) rfl
            obtain ⟨j, ty₀, base, cell, lo, hi, -⟩ := homeIn_within invH hh
            have := ((home.dest.fresh rfl).2 _ rfl _ rfl pos).2.2 _ (List.mem_of_getElem? cell)
              ⟨base, ty₀.size width, eh.writable⟩ (by simp [Cell.span])
            have plen := Ty.encodeIn_length width _ _ _ _ penc
            have hsz := congrArg (Ty.size width) homeTy
            simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, eff, nv] at this
            -- the payload lies in the enum's cell, which the fresh home shares no byte with
            omega } bindOk
      have unitImp : pty = .unit → payload = .unit := fun h => by
        subst h; cases payload <;> simp_all [Ty.encodeIn]
      obtain ⟨keepsB, -, invB, holdsB⟩ := stored_finish readyH stored unitImp
      -- the payload is bound as a `let` binds its value
      have keepsH : Keeps run low.scope low.before none .none fst fstH :=
        (⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ :
          Keeps run low.scope low.before none .none fst { fst with cost := fst.cost + 1 }).then
          (freshA.trans (freshH.mono gM₀.slots)).keeps
      have pre : LetPrefix run low.scope low.before aBind nv fst fstB :=
        ⟨keepsH.then (Keeps.fromFresh keepsB (gM₀.trans growsHome)
          (fun n hn => Nat.le_trans gM₀.slots (home.slotsAbove n hn))
          (fun t cell ht hc s hs pos => by
            cases ht; have := home.bytesAbove cell hc s hs pos; have := gM₀.top; omega)),
          before.inv.allocated,
          (home.fresh aBind growsBind (Nat.le_trans growsBody.size fitsAll)).mono gM₀⟩
      have holdsVar : Holds width (homeIn run low.scope) fstB (varCell run.dataAddr nv) payload :=
        home.holds _ fstB payload (fun n hn => keepsB.slots n
            (home.dest.below n (destReads_slots hn).1).1
            (fun cell hc hn' =>
              absurd hn' ((home.dest.fresh rfl).1 n (destReads_slots hn).1 cell hc))
            (destReads_slots hn).2)
          unitImp (fun cell hc => holdsB _ cell rfl hc)
      have soundArm : ∀ visit ∈ Borrow.NoAlias.visits run.core arm (st.tick.push payload),
          VisitOk width run.core visit := fun visit mem =>
        soundAll visit (List.mem_cons_of_mem _ (by rw [at_.visit]; exact mem))
      have down := ((Bool.and_eq_true _ _).mp (soundArm _ (visits_self _ _ _)).1).1
      have invBody := (invB.realloc before.inv.allocated).push pre.fresh holdsVar down
      have destBody : ∀ t, chk.ty = some t →
          DestOk run (low.scope.push nv) aBind fstB t low.dest target ∧
            ∀ n ∈ destReads low.dest, fstB.frame.slots n = fst.frame.slots n := fun t ht =>
        ((before.dest t ht).push (fun n hn => (pre.fresh.slots n hn).1)
          (fun off h => (pre.fresh.bytes off h).1)).keep pre.keeps.push pre.fresh.grows
      -- the arm's body runs in the scope with the payload
      obtain ⟨tk, typedArm, same⟩ := armsTy_at armsTyOk hat hk
      obtain ⟨_, borrowArm⟩ := borrowArms_at borrowedArms hat hk
      obtain ⟨fuelBody, finBody⟩ := at_.sim width simArms run
        ⟨low.scope.push nv, low.dest, aBind, aBody, bodyCode⟩
        ⟨chk.ctx.push pty .payload, tk, chk.loans, chk.liveAfter⟩ target (st.tick.push payload)
        fstB outArm
        { lowered := bodyOk, fits := fitsAll, typed := typedArm, borrowed := ⟨_, borrowArm⟩
          agrees := before.agrees.push pty vhome rfl
          callees := before.callees.mono ⟨fun x m => by simpa [callSites] using at_.calls x m,
            fun x m => by simpa [externSites] using at_.externs x m,
            fun x m => by simpa [syscallSites] using at_.syscalls x m⟩
          inv := invBody, sound := soundArm
          dest := fun t ht => (destBody t (same t ht)).1 } evalA
      -- the arm's value holds no reference to the payload
      have noEscape : ∀ v', outArm.signal = .normal v' → target = .fresh →
          Borrow.NoAlias.pointsBelow (cellsOf run low.scope).length v' = true := by
        intro v' sig _
        rw [← before.inv.cells.1]
        refine (before.sound _ (visits_self _ _ _)).2 v' outArm.state.pop ?_
        rw [evalMatch]; simp [Outcome.pop, sig]
      refine ⟨_, ?_, (finBody.leaveLet pre (fun t ht => ⟨before.dest t (same t ht),
        (destBody t (same t ht)).2⟩) noEscape).retype same⟩
      rw [← codeEq]
      exact Ends.seqs_cons reachH (Ends.seqs_cons reachB ⟨finBody.fueled, fuelBody, rfl⟩))
  obtain ⟨-, fuel, exec⟩ : Ends run.flat low.code fst o' := by
    rw [← lowCode]
    exact Ends.seqs_cons (Reaches.tick fst 1) (Ends.seqs_cons found.reach (Ends.seqs_cons load ends))
  exact ⟨fuel, by rw [exec]; exact goal⟩

end Millipede.Lower.Sim
