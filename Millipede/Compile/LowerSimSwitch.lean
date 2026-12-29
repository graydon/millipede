module

import Millipede.Compile.LowerSimValueProofs
public import Millipede.Compile.LowerSimControlProofs

/-!
# The simulation of a `match` on numerals

`switch_sim` proves that a `match` on numerals simulates when its arms and its default do. Its
code finds the scrutinee's word and then runs a chain of tests, one per case, each comparing the
word with the case's numeral into a fresh slot and running the case's arm when they are equal.
`cases_ends` follows the chain to the arm Core runs, or to the default, and `branch_finish`
gives that arm's finish from the state after the tests, which change only temporaries.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {w : Nat} {ctx : Flat.Ctx w}

/-- Arm `k` of a list of arms. -/
@[expose] public def armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => armAt rest k

/-- What the chain of tests of a `match` on numerals needs: the scrutinee's number `n` in its
operand, whose slot was allocated before the chain, and numbers and cases below `2 ^ w`. This is
proof-only evidence. -/
public structure ChainReady (alloc : Alloc) (fst : Flat.State w) (op : Flat.Operand) (cases : List Nat)
    (n : Nat) : Prop where
  /-- the word width is nonzero -/
  w_pos : 0 < w
  /-- the operand holds the number -/
  word : op.eval fst.frame = BitVec.ofNat w n
  /-- the operand's slot was allocated before the chain -/
  below : ∀ j, op = .slot j → j < alloc.nextSlot
  /-- the number fits a word -/
  small : n < 2 ^ w
  /-- the cases fit a word -/
  casesSmall : ∀ c ∈ cases, c < 2 ^ w

/-- One test of a chain compares the scrutinee's number with `c` into a fresh slot `t` and runs
`thenCode` when they are equal and `elseCode` otherwise, from a state that differs only in that
slot, where the operand still holds the number. -/
public theorem ChainReady.test {alloc : Alloc} {fst : Flat.State w} {op : Flat.Operand} {cases : List Nat}
    {n c t : Nat} {thenCode elseCode : Flat.Stmt} {G : Flat.Outcome w → Prop}
    (ready : ChainReady alloc fst op cases n) (above : alloc.nextSlot ≤ t) (cSmall : c < 2 ^ w)
    (next :
      ∀ fst',
        OnlyFresh alloc fst fst' →
          op.eval fst'.frame = BitVec.ofNat w n →
          ∃ o, Ends ctx (if n = c then thenCode else elseCode) fst' o ∧ G o) :
    ∃ o,
      Ends ctx (.seq (.bin t .eq op (.imm c)) (.ite (.slot t) thenCode elseCode)) fst o ∧ G o := by
  obtain ⟨w_pos, word, below, small, -⟩ := ready
  have fresh :=
    OnlyFresh.set (fst := fst) above (Flat.BinOp.eval .eq (op.eval fst.frame) (BitVec.ofNat w c))
  obtain ⟨o, ends, goal⟩ := next _ fresh (by rw [fresh.operand below, word])
  refine ⟨o, Ends.seq_normal (Reaches.bin _ _ _ _ _) ?_, goal⟩
  by_cases same : n = c
  · subst same; exact Ends.ite_true (by simp [Flat.BinOp.eval, word]; omega) (by simpa using ends)
  · refine Ends.ite_false ?_ (by simpa [same] using ends)
    simp only [Operand.eval_slot, Frame.set_slots, ↓reduceIte, Flat.BinOp.eval, word]
    exact ite_eq_right_iff.2 fun h => absurd ((ofNat_eq_iff n c small cSmall).1 h) same

/-- The chain of tests that `lowerCases` writes runs the arm of the first case equal to the
scrutinee's number, or the default when there is none, from a state that differs from the chain's
first only in temporaries. -/
private theorem cases_ends {scope : Scope} {dflt : Flat.Stmt} {op : Flat.Operand} {dest : Dest}
    {G : Flat.Outcome w → Prop} {n : Nat} :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State w),
      lowerCases scope cases arms dflt op dest m = .ok (code, m') →
        ChainReady m fst op cases n →
        (firstCase cases n = none →
          ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx dflt fst' o ∧ G o) →
        (∀ k arm m₀ m₀' armCode,
          firstCase cases n = some k →
            armAt arms k = some arm →
            lowerExp scope arm dest m₀ = .ok (armCode, m₀') →
            Alloc.Grows m m₀ →
            Alloc.Grows m₀' m' →
            ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx armCode fst' o ∧ G o) →
        ∃ o, Ends ctx code fst o ∧ G o
  | [], .nil, m, m', code, fst, lowered, _, dfltOk, _ => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact dfltOk rfl fst (OnlyFresh.refl _ _)
  | c :: cs, .cons arm rest, m, m', code, fst, lowered, ready, dfltOk, armOk => by
    simp only [lowerCases_cons_cons, testEq, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain
      ⟨⟨tc, test⟩, a₁, ⟨t, a₀, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, armCode, a₂, armOk', others, a₃,
        othersOk, rfl, rfl⟩ :=
      lowered
    have gArm := lowerExp_grows _ _ _ _ _ _ armOk'
    have gOthers := lowerCases_grows _ _ _ _ _ _ _ _ _ othersOk
    have grows₁ : Alloc.Grows m a₂ :=
      ⟨by
        have := gArm.slots; simp only at this; omega, gArm.top, gArm.size, gArm.fit, gArm.align,
        gArm.work⟩
    refine ready.test (Nat.le_refl _) (ready.casesSmall c (by simp)) fun fst₁ fresh₁ word => ?_
    by_cases same : n = c
    · subst same
      simpa using
        armOk 0 arm _ _ armCode (by simp [firstCase]) rfl armOk' (Alloc.Grows.bump m 1) gOthers fst₁
          fresh₁
    have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by
      simp [firstCase, Ne.symm same]
    simpa [same] using
      cases_ends cs rest a₂ _ others fst₁ othersOk
        ⟨ready.w_pos, word, fun j h => Nat.lt_of_lt_of_le (ready.below j h) grows₁.slots,
          ready.small, fun c' h => ready.casesSmall c' (by simp [h])⟩
        (fun none fst' fresh =>
          dfltOk (by simp [rest', none]) fst' (fresh₁.trans (fresh.mono grows₁.slots)))
        (fun k arm' m₀ m₀' code' first at_ low g₀ g₁ fst' fresh =>
          armOk (k + 1) arm' m₀ m₀' code' (by simp [rest', first]) (by simpa [armAt] using at_) low
            (grows₁.trans g₀) g₁ fst' (fresh₁.trans (fresh.mono grows₁.slots)))
  | [], .cons _ _, _, _, _, _, lowered, _, _, _ => by simp [lowerCases_nil_cons] at lowered
  | _ :: _, .nil, _, _, _, _, lowered, _, _, _ => by simp [lowerCases_cons_nil] at lowered

/-- What the wide chain of tests of a 32-bit `match` on 64-bit numerals needs: the scrutinee's
low and high 32-bit words, whose slots were allocated before the chain, and numbers and cases below
`2 ^ 64`. This is proof-only evidence. -/
public structure ChainReadyWide (alloc : Alloc) (fst : Flat.State 32) (lo hi : Flat.Operand)
    (cases : List Nat) (n : Nat) : Prop where
  /-- the low operand holds the low 32 bits -/
  loWord : lo.eval fst.frame = BitVec.ofNat 32 (n % 2 ^ 32)
  /-- the high operand holds the high 32 bits -/
  hiWord : hi.eval fst.frame = BitVec.ofNat 32 (n / 2 ^ 32)
  /-- the operands' slots were allocated before the chain -/
  below : ∀ j, (lo = .slot j ∨ hi = .slot j) → j < alloc.nextSlot
  /-- the number fits 64 bits -/
  small : n < 2 ^ 64
  /-- the cases fit 64 bits -/
  casesSmall : ∀ c ∈ cases, c < 2 ^ 64

/-- One test of a wide chain compares `lo` with `c % 2 ^ 32` and `hi` with `c / 2 ^ 32`, takes
their conjunction into `t`, and branches to `thenCode` when `n = c` and `elseCode` otherwise. -/
public theorem ChainReadyWide.test {ctx : Flat.Ctx 32} {alloc : Alloc} {fst : Flat.State 32}
    {lo hi : Flat.Operand} {cases : List Nat} {n c t₁ t₂ t : Nat}
    {thenCode elseCode : Flat.Stmt} {G : Flat.Outcome 32 → Prop}
    (ready : ChainReadyWide alloc fst lo hi cases n)
    (above₁ : alloc.nextSlot ≤ t₁) (above₂ : t₁ < t₂) (above₃ : t₂ < t) (cSmall : c < 2 ^ 64)
    (next :
      ∀ fst',
        OnlyFresh alloc fst fst' →
          lo.eval fst'.frame = BitVec.ofNat 32 (n % 2 ^ 32) →
          hi.eval fst'.frame = BitVec.ofNat 32 (n / 2 ^ 32) →
          ∃ o, Ends ctx (if n = c then thenCode else elseCode) fst' o ∧ G o) :
    ∃ o,
      Ends ctx
        (seqs [.bin t₁ .eq lo (.imm (c % 2 ^ 32)), .bin t₂ .eq hi (.imm (c / 2 ^ 32)),
          .bin t .band (.slot t₁) (.slot t₂), .ite (.slot t) thenCode elseCode])
        fst o ∧ G o := by
  obtain ⟨loWord, hiWord, below, small, -⟩ := ready
  let v₁ := Flat.BinOp.eval .eq (lo.eval fst.frame) (BitVec.ofNat 32 (c % 2 ^ 32))
  let v₂ := Flat.BinOp.eval .eq (hi.eval fst.frame) (BitVec.ofNat 32 (c / 2 ^ 32))
  let v₃ := Flat.BinOp.eval .band v₁ v₂
  let f₁ : Flat.State 32 := { fst with frame := fst.frame.set t₁ v₁ }
  let f₂ : Flat.State 32 := { f₁ with frame := f₁.frame.set t₂ v₂ }
  let f₃ : Flat.State 32 := { f₂ with frame := f₂.frame.set t v₃ }
  have fresh₁ := OnlyFresh.set (fst := fst) above₁ v₁
  have fresh₂ : OnlyFresh alloc fst f₂ :=
    fresh₁.trans (OnlyFresh.set (fst := f₁) (by omega) v₂)
  have fresh₃ : OnlyFresh alloc fst f₃ :=
    fresh₂.trans (OnlyFresh.set (fst := f₂) (by omega) v₃)
  have r₁ : Reaches ctx (.bin t₁ .eq lo (.imm (c % 2 ^ 32))) fst f₁ := Reaches.bin _ _ _ _ _
  have hlo₁ : lo.eval f₁.frame = lo.eval fst.frame := fresh₁.operand (fun j hj => below j (.inl hj))
  have hhi₁ : hi.eval f₁.frame = hi.eval fst.frame := fresh₁.operand (fun j hj => below j (.inr hj))
  have r₂ : Reaches ctx (.bin t₂ .eq hi (.imm (c / 2 ^ 32))) f₁ f₂ := by
    simpa [f₁, v₂, hhi₁] using Reaches.bin f₁ t₂ .eq hi (.imm (c / 2 ^ 32))
  have ht₁ : f₂.frame.slots t₁ = v₁ := by
    simp [f₂, f₁, Frame.set_slots, show t₁ ≠ t₂ by omega]
  have r₃ : Reaches ctx (.bin t .band (.slot t₁) (.slot t₂)) f₂ f₃ := by
    simpa only [f₃, v₃, Flat.Operand.eval, ht₁, show f₂.frame.slots t₂ = v₂ by simp [f₂, Frame.set_slots]] using
      Reaches.bin f₂ t .band (.slot t₁) (.slot t₂)
  have ht : f₃.frame.slots t = v₃ := by simp [f₃, Frame.set_slots]
  obtain ⟨o, ends, goal⟩ := next f₃ fresh₃
    (by rw [fresh₃.operand (fun j hj => below j (.inl hj)), loWord])
    (by rw [fresh₃.operand (fun j hj => below j (.inr hj)), hiWord])
  refine ⟨o, Ends.seqs_cons r₁ (Ends.seqs_cons r₂ (Ends.seqs_cons r₃ ?_)), goal⟩
  by_cases same : n = c
  · subst same
    have hv₃ : v₃ = BitVec.ofNat 32 1 := by
      simp [v₃, v₁, v₂, Flat.BinOp.eval, loWord, hiWord]
    exact Ends.ite_true (by simp [ht, hv₃]) (by simpa using ends)
  · have hv₃ : v₃ = 0#32 := by
      have hne : n % 2 ^ 32 ≠ c % 2 ^ 32 ∨ n / 2 ^ 32 ≠ c / 2 ^ 32 := by omega
      simp only [v₃, v₁, v₂, Flat.BinOp.eval, loWord, hiWord]
      rcases hne with hne | hne
      · have hne' : BitVec.ofNat 32 (n % 2 ^ 32) ≠ BitVec.ofNat 32 (c % 2 ^ 32) := fun h =>
          hne ((ofNat_eq_iff (n % 2 ^ 32) (c % 2 ^ 32) (Nat.mod_lt _ (by decide))
            (Nat.mod_lt _ (by decide))).1 h)
        simp [hne']
      · have hne' : BitVec.ofNat 32 (n / 2 ^ 32) ≠ BitVec.ofNat 32 (c / 2 ^ 32) := fun h =>
          hne ((ofNat_eq_iff (n / 2 ^ 32) (c / 2 ^ 32) (by omega) (by omega)).1 h)
        simp [hne']
    exact Ends.ite_false (by simp [ht, hv₃]) (by simpa [same] using ends)

/-- The chain of tests that `lowerCasesWide` writes runs the matching arm or default. -/
private theorem casesWide_ends {ctx : Flat.Ctx 32} {scope : Scope} {dflt : Flat.Stmt}
    {lo hi : Flat.Operand} {dest : Dest} {G : Flat.Outcome 32 → Prop} {n : Nat} :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State 32),
      lowerCasesWide scope cases arms dflt lo hi dest m = .ok (code, m') →
        ChainReadyWide m fst lo hi cases n →
        (firstCase cases n = none →
          ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx dflt fst' o ∧ G o) →
        (∀ k arm m₀ m₀' armCode,
          firstCase cases n = some k →
            armAt arms k = some arm →
            lowerExp scope arm dest m₀ = .ok (armCode, m₀') →
            Alloc.Grows m m₀ →
            Alloc.Grows m₀' m' →
            ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx armCode fst' o ∧ G o) →
        ∃ o, Ends ctx code fst o ∧ G o
  | [], .nil, m, m', code, fst, lowered, _, dfltOk, _ => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact dfltOk rfl fst (OnlyFresh.refl _ _)
  | c :: cs, .cons arm rest, m, m', code, fst, lowered, ready, dfltOk, armOk => by
    simp only [lowerCasesWide, testEq, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨⟨tc1, eqLo⟩, a₁, ⟨t₁, a₀, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      ⟨tc2, eqHi⟩, a₂, ⟨t₂, a₁', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      t, a₃, ⟨rfl, rfl⟩, armCode, a₄, armOk', others, a₅, othersOk, rfl, rfl⟩ := lowered
    have gArm := lowerExp_grows _ _ _ _ _ _ armOk'
    have gOthers := lowerCasesWide_grows _ _ _ _ _ _ _ _ _ _ othersOk
    have grows₁ : Alloc.Grows m a₄ :=
      ⟨by have := gArm.slots; simp only at this; omega, gArm.top, gArm.size, gArm.fit, gArm.align,
        gArm.work⟩
    refine ready.test (Nat.le_refl _) (by simp) (by simp) (ready.casesSmall c (by simp))
      fun fst₁ fresh₁ loW hiW => ?_
    by_cases same : n = c
    · subst same
      simpa using
        armOk 0 arm _ _ armCode (by simp [firstCase]) rfl armOk' (Alloc.Grows.bump m 3) gOthers fst₁
          fresh₁
    have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by
      simp [firstCase, Ne.symm same]
    simpa [same] using
      casesWide_ends cs rest a₄ _ others fst₁ othersOk
        ⟨loW, hiW, fun j h => Nat.lt_of_lt_of_le (ready.below j h) grows₁.slots,
          ready.small, fun c' h => ready.casesSmall c' (by simp [h])⟩
        (fun none fst' fresh =>
          dfltOk (by simp [rest', none]) fst' (fresh₁.trans (fresh.mono grows₁.slots)))
        (fun k arm' m₀ m₀' code' first at_ low g₀ g₁ fst' fresh =>
          armOk (k + 1) arm' m₀ m₀' code' (by simp [rest', first])
            (by simpa [armAt] using at_) low (grows₁.trans g₀) g₁ fst'
            (fresh₁.trans (fresh.mono grows₁.slots)))

/-! ## Arms -/

/-- What arm `k` of a list is when it is `arm`: it runs, is visited and simulates as `arm`, and
makes only the list's calls. This is proof-only evidence. -/
public structure ArmAt (arms : ExpList) (k : Nat) (arm : Exp) : Prop where
  /-- it runs as the arm -/
  eval : ∀ ctx st, arms.evalArm ctx k st = arm.eval ctx st
  /-- it is visited as the arm -/
  visit : ∀ ctx st, Borrow.NoAlias.visitArm ctx arms k st = Borrow.NoAlias.visits ctx arm st
  /-- it simulates when the list does -/
  sim : ∀ width, ArmsSim width arms → ExpSim width arm
  /-- its calls are among the list's -/
  calls : ∀ x ∈ callSites arm, x ∈ callSites.armSites arms
  /-- its C calls are among the list's -/
  externs : ∀ x ∈ externSites arm, x ∈ externSites.armSites arms
  /-- its system calls are among the list's -/
  syscalls : ∀ x ∈ syscallSites arm, x ∈ syscallSites.armSites arms

/-- Arm `k` of a list is what `ArmAt` says. -/
public theorem armAt_some :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm → ArmAt arms k arm
  | .cons _ _, 0, _, h => by
    simp only [armAt, Option.some.injEq] at h; subst h
    exact
      ⟨fun _ _ => rfl, fun _ _ => by simp [Borrow.NoAlias.visitArm], fun _ h => h.1, fun _ m =>
        List.mem_append_left _ m, fun _ m => List.mem_append_left _ m, fun _ m =>
        List.mem_append_left _ m⟩
  | .cons _ rest, k + 1, _, h => by
    have ih := armAt_some (arms := rest) h
    exact
      ⟨ih.eval, fun _ _ => by simp [Borrow.NoAlias.visitArm, ih.visit], fun w h => ih.sim w h.2,
        fun x m => by simp [callSites.armSites, ih.calls x m], fun x m => by
        simp [externSites.armSites, ih.externs x m], fun x m => by
        simp [syscallSites.armSites, ih.syscalls x m]⟩
  | .nil, _, _, h => by simp [armAt] at h

/-- Each arm of a `match` on numerals has a type that is the arms' whenever it is some type. -/
public theorem casesTy_at {ctx : Check.Ctx} :
    ∀ {count : Nat} {arms : ExpList} {ty : Option Ty} {k : Nat} {arm : Exp},
      Check.casesTy ctx count arms = .ok ty →
        armAt arms k = some arm →
        ∃ tk, Check.typeOf ctx arm = .ok tk ∧ ∀ t, tk = some t → ty = some t
  | n + 1, .cons a rest, ty, k, arm, h, at_ => by
    obtain ⟨ta, ha, trest, hrest, joined⟩ := by simpa only [Check.casesTy, except_bind_ok] using h
    have both := join_some joined
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at at_; subst at_; exact ⟨ta, ha, both.1⟩
    | succ k =>
      obtain ⟨tk, typed, same⟩ := casesTy_at (count := n) hrest at_
      exact ⟨tk, typed, fun t ht => both.2 t (same t ht)⟩
  | 0, .nil, _, _, _, _, at_ => by simp [armAt] at at_
  | 0, .cons _ _, _, _, _, h, _ | _ + 1, .nil, _, _, _, h, _ => by simp [Check.casesTy] at h

/-- Each arm of a `match` on numerals passes the borrow checker when the arms do. -/
private theorem borrowCases_at {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {r : List Borrow.Target},
      Borrow.borrowCases ctx loans live arms = .ok r →
        armAt arms k = some arm → ∃ r', Borrow.borrowExp ctx loans live arm = .ok r'
  | .cons a rest, k, arm, r, h, at_ => by
    obtain ⟨ra, ha, rrest, hrest, -⟩ := by simpa only [Borrow.borrowCases, except_bind_ok] using h
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at at_; subst at_; exact ⟨ra, ha⟩
    | succ k => exact borrowCases_at hrest at_
  | .nil, _, _, _, _, at_ => by simp [armAt] at at_

/-! ## `match` on numerals -/

/-- How the checker sees a `match` on numerals: a scalar scrutinee, cases that fit its type,
and arms and a default whose types join into the `match`'s. -/
public theorem typed_switch {ctx : Check.Ctx} {scrut : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp} {ty : Option Ty} (h : Check.typeOf ctx (.switch scrut cases arms dflt) = .ok ty) :
    ∃ s armsTy dfltTy,
      Check.atomTy ctx scrut = .ok (.scalar s) ∧
        s ≠ .i32 ∧
        (∀ c ∈ cases, c < s.size ctx.width) ∧
        Check.casesTy ctx cases.length arms = .ok armsTy ∧
        Check.typeOf ctx dflt = .ok dfltTy ∧
        Check.join armsTy dfltTy "the arms of a `match`" = .ok ty := by
  obtain ⟨t, typed, rest⟩ := by simpa only [Check.typeOf, except_bind_ok] using h
  cases t <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at rest
  split at rest
  · next
      hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨armsTy, hArms, dfltTy, hDflt, hJoin⟩ := by simpa only [except_bind_ok] using rest
      exact ⟨_, armsTy, dfltTy, typed, hcond.1, hcond.2, hArms, hDflt, hJoin⟩
  · cases rest

/-- A `match` on numerals simulates when its arms and its default do. The scrutinee's code
leaves its word, `cases_ends` follows the chain of tests to the arm Core runs or to the default,
and `branch_ends` gives that branch's finish as the `match`'s. -/
public theorem switch_sim (width : Width) {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    (simArms : ArmsSim width arms) (simDflt : ExpSim width dflt) :
    ExpSim width (.switch scrut cases arms dflt) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨_, _, scrutTyL⟩, m₀, h₀, rest⟩ := by
    simpa only [lowerExp_switch, M.bind_ok] using before.lowered
  obtain ⟨s, armsTy, dfltTy, scrutTy, notI32, fits, armsTyped, dfltTyped, joined⟩ :=
    typed_switch before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨-, -, _, borrowArms, _, borrowDflt, -⟩ := borrowed
  have both := join_some joined
  have soundAll := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundAll
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval soundAll
  cases hn : scrut.evalNat width st.cells with
  | none => simp [hn] at eval
  | some n =>
    simp only [hn] at eval soundAll
    obtain ⟨s', vScrut⟩ : ∃ s, scrut.eval width st.cells = some (.scalar s n) := by
      cases hn' : Atom.eval width st.cells scrut <;> simp only [Atom.evalNat, hn'] at hn
      · cases hn
      · cases ‹Val› <;> cases hn; exact ⟨_, rfl⟩
    have inv₀ := before.inv.tick
    have g₀ := grows_atomSrc _ _ _ _ _ h₀
    have invM₀ : Inv run low.scope m₀ st.tick { fst with cost := fst.cost + 1 } :=
      { inv₀ with
        allocated :=
          { slots := fun n h => ⟨Nat.lt_of_lt_of_le (inv₀.allocated.slots n h).1 g₀.slots,
              (inv₀.allocated.slots n h).2⟩
            hidden := fun n h => Nat.lt_of_lt_of_le (inv₀.allocated.hidden n h) g₀.slots
            data := fun v hv off h => Nat.le_trans (inv₀.allocated.data v hv off h) g₀.top
            top := g₀.fit inv₀.allocated.top } }
    obtain rfl := inv₀.atom_scalar before.agrees scrutTy vScrut
    have htyL : scrutTyL = .scalar s' := atomSrc_typed before.agrees scrutTy h₀
    have hWideEq : Ty.isWide low.scope.width scrutTyL = Ty.isWide width (.scalar s') := by
      rw [htyL, before.inv.scopeWidth]
    dsimp only at rest
    by_cases hwide : Ty.isWide width (.scalar s') = true
    · simp only [hWideEq, hwide, ↓reduceIte] at rest
      obtain ⟨⟨c, alo, ahi⟩, m₁, h₁, dfltCode, m₂, h₂, chain, _, h₃, lowCode, rfl⟩ := by
        simpa only [M.bind_ok, M.pure_ok, seqs] using rest
      dsimp only at h₃
      have hwLt : width.bytes < s'.bytes width := by simpa [Ty.isWide] using hwide
      have hw32 : width = .w32 ∧ (s' = .u64 ∨ s' = .i64) := by
        rcases width.valid with h | h
        · have hw : width = .w32 := by cases width; simp at h; subst h; rfl
          refine ⟨hw, ?_⟩
          cases s' <;> simp [Scalar.bytes, hw, Width.bytes, Width.bits, Width.w32] at hwLt <;> simp
        · exfalso; cases s' <;> simp [Scalar.bytes, h, Width.bytes, Width.bits] at hwLt
      obtain ⟨rfl, hw32s⟩ := hw32
      have g₁ := grows_atomWide _ _ _ _ _ h₁
      have g₂ := lowerExp_grows _ _ _ _ _ _ h₂
      obtain ⟨fst₁, exec₁, fresh₁, hlo, hhi⟩ := atomWide_word invM₀ h₁ vScrut hwLt
      have start :
        ∀ {fst'},
          OnlyFresh m₂ fst₁ fst' → OnlyFresh low.before { fst with cost := fst.cost + 1 } fst' :=
        fun fresh => (fresh₁.mono g₀.slots).trans (fresh.mono (g₀.trans (g₁.trans g₂)).slots)
      have hsmall : n < 2 ^ 64 := by
        have := inv₀.atom_lt vScrut
        rcases hw32s with rfl | rfl <;> simpa [Scalar.size] using this
      have hcasesSmall : ∀ c' ∈ cases, c' < 2 ^ 64 := fun c' mem => by
        have := fits c' mem
        rw [before.agrees.width] at this
        rcases hw32s with rfl | rfl <;> simpa [Scalar.size] using this
      have hbelow := atomWide_below invM₀ vScrut h₁
      obtain ⟨o, ends, finish⟩ :=
        casesWide_ends (ctx := run.flat)
          (G := Finish run low.scope low.before chk.ty low.dest fst out)
          cases arms m₂ _ chain fst₁ h₃
          { loWord := hlo, hiWord := hhi
            below := fun j hj => Nat.lt_of_lt_of_le
              (hbelow j (by rcases hj with hj | hj <;> simp [hj, operandSlots])) g₂.slots
            small := hsmall
            casesSmall := hcasesSmall }
          (fun none fst' fresh => by
            simp only [none] at eval soundAll
            exact
              branch_ends (low := low) (branchLow := ⟨low.scope, low.dest, m₁, m₂, dfltCode⟩)
                simDflt
                ⟨h₂, g₀.trans g₁, lowerCasesWide_grows _ _ _ _ _ _ _ _ _ _ h₃, dfltTyped, both.2,
                  ⟨_, borrowDflt⟩,
                  ⟨fun x h => by simp [callSites, h], fun x h => by simp [externSites, h],
                    fun x h => by simp [syscallSites, h]⟩⟩
                before (start fresh) (fun v m => soundAll v (List.mem_cons_of_mem _ m)) eval)
          (fun k arm m₃ m₃' armCode first at_ lowArm g g' fst' fresh => by
            have ar := armAt_some at_
            simp only [first, ar.eval, ar.visit] at eval soundAll
            obtain ⟨tk, armTyped, same⟩ := casesTy_at armsTyped at_
            exact
              branch_ends (low := low) (branchLow := ⟨low.scope, low.dest, m₃, m₃', armCode⟩)
                (ar.sim .w32 simArms)
                ⟨lowArm, g₀.trans (g₁.trans (g₂.trans g)), g', armTyped, fun t ht => both.1 t (same t ht),
                  borrowCases_at borrowArms at_,
                  ⟨fun x h => by simp [callSites, ar.calls x h],
                    fun x h => by simp [externSites, ar.externs x h],
                    fun x h => by simp [syscallSites, ar.syscalls x h]⟩⟩
                before (start fresh) (fun v m => soundAll v (List.mem_cons_of_mem _ m)) eval)
      obtain ⟨fueled, fuel, ran⟩ :=
        Ends.seq_normal (Reaches.tick (ctx := run.flat) fst 1) (Ends.seq_normal exec₁ ends)
      exact ⟨fuel, by rw [← lowCode, ran]; exact finish⟩
    · have hnw : Ty.isWide low.scope.width scrutTyL = false :=
        Bool.eq_false_iff.2 (fun h => hwide (hWideEq ▸ h))
      rw [ite_eq_right (fun h => absurd h (by simp [hnw]))] at rest
      obtain ⟨⟨c, op⟩, m₁, h₁, dfltCode, m₂, h₂, chain, _, h₃, lowCode, rfl⟩ := by
        simpa only [M.bind_ok, M.pure_ok, seqs] using rest
      dsimp only at h₃
      have g₁ := grows_atomOperand _ _ _ _ _ h₁
      have g₂ := lowerExp_grows _ _ _ _ _ _ h₂
      obtain ⟨fuel₁, fst₁, exec₁, fresh₁, word⟩ := atomOperand_word invM₀ h₁ vScrut
      rw [Scalar.word_of_ne width notI32] at word
      have start :
        ∀ {fst'},
          OnlyFresh m₂ fst₁ fst' → OnlyFresh low.before { fst with cost := fst.cost + 1 } fst' :=
        fun fresh => (fresh₁.mono g₀.slots).trans (fresh.mono (g₀.trans (g₁.trans g₂)).slots)
      have hle : s'.size width ≤ 2 ^ width.bits := by
        have hnb : s'.bytes width ≤ width.bytes :=
          Nat.le_of_not_lt fun hlt => hwide (by simp [Ty.isWide, hlt])
        rcases width.valid with h | h <;> cases s' <;>
          simp [Scalar.bytes, Scalar.size, Width.bytes, h] at hnb ⊢ <;> omega
      obtain ⟨o, ends, finish⟩ :=
        cases_ends (ctx := run.flat) (G := Finish run low.scope low.before chk.ty low.dest fst out)
          cases arms m₂ _ chain fst₁ h₃
          { w_pos := by rcases width.valid with h | h <;> simp [h]
            word := word
            below := fun j hj => Nat.lt_of_lt_of_le (atomOperand_below invM₀ (hj ▸ h₁)) g₂.slots
            small := Nat.lt_of_lt_of_le (inv₀.atom_lt vScrut) hle
            casesSmall := fun c' mem =>
              Nat.lt_of_lt_of_le (fits c' mem)
                (by rw [before.agrees.width, before.inv.scopeWidth]; exact hle) }
          (fun none fst' fresh => by
            simp only [none] at eval soundAll
            exact
              branch_ends (low := low) (branchLow := ⟨low.scope, low.dest, m₁, m₂, dfltCode⟩) simDflt
                ⟨h₂, g₀.trans g₁, lowerCases_grows _ _ _ _ _ _ _ _ _ h₃, dfltTyped, both.2, ⟨_, borrowDflt⟩,
                  ⟨fun x h => by simp [callSites, h], fun x h => by simp [externSites, h], fun x h =>
                    by simp [syscallSites, h]⟩⟩
                before (start fresh) (fun v m => soundAll v (List.mem_cons_of_mem _ m)) eval)
          (fun k arm m₀ m₀' armCode first at_ lowArm g g' fst' fresh => by
            have ar := armAt_some at_
            simp only [first, ar.eval, ar.visit] at eval soundAll
            obtain ⟨tk, armTyped, same⟩ := casesTy_at armsTyped at_
            exact
              branch_ends (low := low) (branchLow := ⟨low.scope, low.dest, m₀, m₀', armCode⟩)
                (ar.sim width simArms)
                ⟨lowArm, g₀.trans (g₁.trans (g₂.trans g)), g', armTyped, fun t ht => both.1 t (same t ht),
                  borrowCases_at borrowArms at_,
                  ⟨fun x h => by simp [callSites, ar.calls x h], fun x h => by
                    simp [externSites, ar.externs x h], fun x h => by
                    simp [syscallSites, ar.syscalls x h]⟩⟩
                before (start fresh) (fun v m => soundAll v (List.mem_cons_of_mem _ m)) eval)
      obtain ⟨fueled, fuel, ran⟩ :=
        Ends.seq_normal (Reaches.tick (ctx := run.flat) fst 1) (Ends.seq_normal ⟨fuel₁, exec₁⟩ ends)
      exact ⟨fuel, by rw [← lowCode, ran]; exact finish⟩

/-- Inputs locating one arm inside a borrow-checked switch. This is data. -/
public structure BorrowCaseQuery where
  /-- typing context of the switch -/
  ctx : Check.Ctx
  /-- active borrow loans -/
  loans : List Borrow.Loan
  /-- live variable levels after the switch -/
  live : List Nat
  /-- switch arm expressions -/
  arms : ExpList
  /-- index of the selected arm -/
  idx : Nat
  /-- selected arm expression -/
  arm : Exp

/-- Borrow checking a list of switch arms implies borrow checking the selected arm succeeds. -/
public theorem borrowCases_at_ok (q : BorrowCaseQuery) {r : List Borrow.Target}
    (h : Borrow.borrowCases q.ctx q.loans q.live q.arms = .ok r)
    (hat : armAt q.arms q.idx = some q.arm) :
    ∃ r', Borrow.borrowExp q.ctx q.loans q.live q.arm = .ok r' :=
  borrowCases_at h hat

end Millipede.Lower.Sim
