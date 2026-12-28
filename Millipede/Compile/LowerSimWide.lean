module

public import Millipede.Compile.LowerSimCopy

/-!
# Simulation of wide 64-bit operations on 32-bit targets

When `width.bits = 32`, 64-bit scalars (`UInt64` and `Int64`) are lowered into pairs of 32-bit
words by `neg64Code`, `udiv64Code`, `binWideCode`, and `binWideCmpCode`. This module proves that
those lowered sequences compute the exact 64-bit Core results.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

public theorem two_pow_32 : (2 : Nat) ^ 32 = 4294967296 := by decide
public theorem two_pow_64 : (2 : Nat) ^ 64 = 4294967296 * 4294967296 := by decide

private theorem eval_set_ne {w : Nat} (fr : Flat.Frame w) (op : Flat.Operand) {k : Nat}
    (v : Word w) (hne : ∀ m ∈ operandSlots op, m ≠ k) :
    op.eval (fr.set k v) = op.eval fr := by
  cases op with
  | imm _ => rfl
  | slot m =>
    have hm : m ≠ k := hne m (by simp [operandSlots])
    simp [Flat.Operand.eval, Frame.set_slots, hm]

/-- Run a straight-line register-only `Flat.Stmt` (`.skip`, `.mov`, `.bin`, `.seq`) on a frame. -/
@[expose] public def execPure {w : Nat} (fr : Flat.Frame w) : Flat.Stmt → Option (Flat.Frame w)
  | .skip => some fr
  | .mov dst src => some (fr.set dst (src.eval fr))
  | .bin dst op lhs rhs => some (fr.set dst (op.eval (lhs.eval fr) (rhs.eval fr)))
  | .seq first second => (execPure fr first).bind (execPure · second)
  | _ => none

/-- The slot indices written by a straight-line register-only `Flat.Stmt`. -/
@[expose] public def pureWrites : Flat.Stmt → List Nat
  | .mov dst _ => [dst]
  | .bin dst _ _ _ => [dst]
  | .seq first second => pureWrites first ++ pureWrites second
  | _ => []

public theorem Reaches.of_execPure {w : Nat} {ctx : Flat.Ctx w} {code : Flat.Stmt}
    {st : Flat.State w} {fr' : Flat.Frame w} (h : execPure st.frame code = some fr') :
    Reaches ctx code st { st with frame := fr' } := by
  induction code generalizing st fr' with
  | skip => cases h; exact Reaches.skip st
  | mov dst src => cases h; exact Reaches.mov st dst src
  | bin dst op lhs rhs => cases h; exact Reaches.bin st dst op lhs rhs
  | seq a b iha ihb =>
    simp only [execPure] at h
    cases ha : execPure st.frame a with
    | none => simp [ha] at h
    | some fr₁ =>
      simp only [ha, Option.bind_some] at h
      exact Reaches.seq (iha ha) (ihb (st := { st with frame := fr₁ }) h)
  | frameAddr | load | store | call | syscall | ite | block | loop | br | ret | tick => cases h

public theorem execPure_dataAddr {w : Nat} {fr fr' : Flat.Frame w} {code : Flat.Stmt}
    (h : execPure fr code = some fr') : fr'.dataAddr = fr.dataAddr := by
  induction code generalizing fr fr' with
  | skip | mov | bin => cases h; rfl
  | seq a b iha ihb =>
    simp only [execPure] at h
    cases ha : execPure fr a with
    | none => simp [ha] at h
    | some fr₁ => simp only [ha, Option.bind_some] at h; rw [ihb h, iha ha]
  | frameAddr | load | store | call | syscall | ite | block | loop | br | ret | tick => cases h

public theorem execPure_slots {w : Nat} {fr fr' : Flat.Frame w} {code : Flat.Stmt} {k : Nat}
    (h : execPure fr code = some fr') (hk : k ∉ pureWrites code) :
    fr'.slots k = fr.slots k := by
  induction code generalizing fr fr' with
  | skip => cases h; rfl
  | mov | bin =>
    cases h; simp only [pureWrites, List.mem_singleton] at hk
    simp [Frame.set_slots, hk]
  | seq a b iha ihb =>
    simp only [execPure] at h; simp only [pureWrites, List.mem_append, not_or] at hk
    cases ha : execPure fr a with
    | none => simp [ha] at h
    | some fr₁ => simp only [ha, Option.bind_some] at h; rw [ihb h hk.2, iha ha hk.1]
  | frameAddr | load | store | call | syscall | ite | block | loop | br | ret | tick => cases h

public theorem execPure_eval {w : Nat} {fr fr' : Flat.Frame w} {code : Flat.Stmt} {op : Flat.Operand}
    (h : execPure fr code = some fr') (hne : ∀ m ∈ operandSlots op, m ∉ pureWrites code) :
    op.eval fr' = op.eval fr := by
  cases op with
  | imm _ => rfl
  | slot m => exact execPure_slots h (hne m (by simp [operandSlots]))

/-- An operand evaluates identically in two frames that agree on `operandSlots op`. -/
public theorem operand_eval_congr {w : Nat} {f₁ f₂ : Flat.Frame w} (op : Flat.Operand)
    (h : ∀ m ∈ operandSlots op, f₁.slots m = f₂.slots m) :
    op.eval f₁ = op.eval f₂ := by
  cases op with
  | imm _ => rfl
  | slot m => exact h m (by simp [operandSlots])

/-- Common postcondition for 2-slot wide 64-bit operations on 32-bit targets. -/
@[expose] public def WidePairPost (ctx : Flat.Ctx 32) (alloc after : Alloc) (code : Flat.Stmt)
    (rlo rhi : Nat) (st : Flat.State 32) (v : Val) : Prop :=
  ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
    Reaches ctx code st st' ∧
    (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
    st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
    st'.cost = st.cost + (after.work - alloc.work) ∧
    st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
    st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32)

/-- Lift a straight-line `execPure` execution on `st2` (reached from `st`) into `WidePairPost`. -/
public theorem WidePairPost.of_execPure {ctx : Flat.Ctx 32} {alloc after : Alloc}
    {code branch : Flat.Stmt} {rlo rhi : Nat} {st s2 : Flat.State 32} {fr : Flat.Frame 32} {v : Val}
    (hnext : alloc.nextSlot ≤ after.nextSlot) (hwork : alloc.work ≤ after.work)
    (hw_eq : after.work = alloc.work)
    (hreach : Reaches ctx code st { s2 with frame := fr })
    (hexec : execPure s2.frame branch = some fr)
    (hs2_slots : ∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → s2.frame.slots k = st.frame.slots k)
    (hs2_da : s2.frame.dataAddr = st.frame.dataAddr)
    (hs2_mem : s2.mem = st.mem) (hs2_world : s2.world = st.world) (hs2_cost : s2.cost = st.cost)
    (hwrites : ∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → k ∉ pureWrites branch)
    (hrlo : fr.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32))
    (hrhi : fr.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32)) :
    WidePairPost ctx alloc after code rlo rhi st v :=
  ⟨{ s2 with frame := fr }, hnext, hwork, hreach,
    fun k hk h1 h2 => (execPure_slots hexec (hwrites k hk h1 h2)).trans (hs2_slots k hk h1 h2),
    (execPure_dataAddr hexec).trans hs2_da, hs2_mem, hs2_world, by simp [hw_eq, hs2_cost],
    hrlo, hrhi⟩

/-- Bundled operand, slot-disjointness, and input-value hypotheses for 2-slot wide 64-bit binops. -/
public structure WideBinArgs (alloc : Alloc) (rlo rhi : Nat) (alo ahi blo bhi : Flat.Operand)
    (fr : Flat.Frame 32) (a b : Nat) : Prop where
  hrlo_lt : rlo < alloc.nextSlot
  hrhi_lt : rhi < alloc.nextSlot
  hrNe : rlo ≠ rhi
  aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot
  ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot
  bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot
  bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot
  rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi
  rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi
  ha : a < 2 ^ 64
  hb : b < 2 ^ 64
  halo : alo.eval fr = BitVec.ofNat 32 (a % 2 ^ 32)
  hahi : ahi.eval fr = BitVec.ofNat 32 (a / 2 ^ 32)
  hblo : blo.eval fr = BitVec.ofNat 32 (b % 2 ^ 32)
  hbhi : bhi.eval fr = BitVec.ofNat 32 (b / 2 ^ 32)

private theorem add_carry_32 (a b c : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c ≤ 1) :
    ((a + b + c) % 2 ^ 32 = ((a + b) % 2 ^ 32 + c) % 2 ^ 32) ∧
      ((a + b + c) / 2 ^ 32 = (a + b) / 2 ^ 32 + ((a + b) % 2 ^ 32 + c) / 2 ^ 32) := by
  omega

/-- `neg64Code` computes the 64-bit two's complement `(2 ^ 64 - x) % 2 ^ 64` into `(dstLo, dstHi)`,
writing only `dstLo`, `dstHi`, and slots at or above `alloc.nextSlot`. -/
public theorem neg64Code_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {lo hi : Flat.Operand} {dstLo dstHi : Nat} {st : Flat.State 32} {x : Nat}
    (lowered : neg64Code lo hi dstLo dstHi alloc = .ok (code, after))
    (hne : dstLo ≠ dstHi)
    (dstLoBelow : dstLo < alloc.nextSlot) (dstHiBelow : dstHi < alloc.nextSlot)
    (loBelow : ∀ n ∈ operandSlots lo, n < alloc.nextSlot)
    (hiBelow : ∀ n ∈ operandSlots hi, n < alloc.nextSlot)
    (hiNe : hi ≠ .slot dstLo)
    (hlo : lo.eval st.frame = BitVec.ofNat 32 (x % 2 ^ 32))
    (hhi : hi.eval st.frame = BitVec.ofNat 32 (x / 2 ^ 32))
    (hx : x < 2 ^ 64) :
    ∃ st',
      alloc.nextSlot ≤ after.nextSlot ∧
        after.work = alloc.work ∧
          Reaches ctx code st st' ∧
            (∀ k < alloc.nextSlot, k ≠ dstLo → k ≠ dstHi → st'.frame.slots k = st.frame.slots k) ∧
              st'.frame.dataAddr = st.frame.dataAddr ∧
                st'.mem = st.mem ∧
                  st'.world = st.world ∧
                    st'.cost = st.cost ∧
                      st'.frame.slots dstLo = BitVec.ofNat 32 (((2 ^ 64 - x) % 2 ^ 64) % 2 ^ 32) ∧
                        st'.frame.slots dstHi = BitVec.ofNat 32 (((2 ^ 64 - x) % 2 ^ 64) / 2 ^ 32) := by
  simp only [neg64Code, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at lowered
  obtain ⟨brw, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := lowered
  let n0 := alloc.nextSlot
  have hlo_ne : ∀ m ∈ operandSlots lo, m ≠ n0 := fun m hm => by have := loBelow m hm; omega
  have hhi_ne : ∀ m ∈ operandSlots hi, m ≠ n0 := fun m hm => by have := hiBelow m hm; omega
  have hhi_ne_dstLo : ∀ m ∈ operandSlots hi, m ≠ dstLo := fun m hm => by
    cases hi <;> simp [operandSlots] at hm; subst hm; exact fun eq => hiNe (eq ▸ rfl)
  let s1 := st.frame.set n0 (Flat.BinOp.ne.eval (lo.eval st.frame) 0#32)
  let s2 := s1.set dstLo (Flat.BinOp.sub.eval 0#32 (lo.eval s1))
  let s3 := s2.set dstHi (Flat.BinOp.sub.eval 0#32 (hi.eval s2))
  let fr' := s3.set dstHi (Flat.BinOp.sub.eval (s3.slots dstHi) (s3.slots n0))
  have reach : Reaches ctx (seqs [.bin n0 .ne lo (.imm 0), .bin dstLo .sub (.imm 0) lo,
      .bin dstHi .sub (.imm 0) hi, .bin dstHi .sub (.slot dstHi) (.slot n0)]) st
      { st with frame := fr' } :=
    Reaches.of_execPure (by simp only [execPure, seqs, Option.bind_some]; rfl)
  have hlo1 : lo.eval s1 = BitVec.ofNat 32 (x % 2 ^ 32) := by
    rw [eval_set_ne _ _ _ hlo_ne, hlo]
  have hhi2 : hi.eval s2 = BitVec.ofNat 32 (x / 2 ^ 32) := by
    dsimp only [s2, s1]
    rw [eval_set_ne _ _ _ hhi_ne_dstLo, eval_set_ne _ _ _ hhi_ne, hhi]
  have hbrw : s3.slots n0 = BitVec.ofNat 32 (if x % 2 ^ 32 = 0 then 0 else 1) := by
    dsimp only [s3, s2, s1]
    simp only [Frame.set_slots, show n0 ≠ dstHi by omega, show n0 ≠ dstLo by omega,
      Flat.BinOp.eval, hlo, ↓reduceIte]
    have hlt : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt x (by decide)
    by_cases hz : x % 2 ^ 32 = 0
    · simp [hz]
    · have hne0 : BitVec.ofNat 32 (x % 2 ^ 32) ≠ 0#32 := by
        intro eq; have := congrArg BitVec.toNat eq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact hz this
      simp [hz, hne0]
  refine ⟨{ st with frame := fr' }, by simp, rfl, reach, fun k hk h1 h2 => ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [fr', s3, s2, s1, Frame.set_slots, h1, h2, show k ≠ n0 by omega]
  · simp only [fr', s3, s2, Frame.set_slots, hne, ↓reduceIte, Flat.BinOp.eval, hlo1]
    apply BitVec.eq_of_toNat_eq
    have hlt : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt x (by decide)
    have h32 := two_pow_32; have h64 := two_pow_64
    have hdivmod := Nat.div_add_mod x (2 ^ 32)
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hlt]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hmod0 : x % 2 ^ 32 = 0
      · simp [hmod0]; omega
      · have h1 : (2 ^ 64 - x) % 2 ^ 64 % 2 ^ 32 = 2 ^ 32 - x % 2 ^ 32 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
        omega
  · dsimp only [fr']; simp only [Frame.set_slots, ↓reduceIte]; rw [hbrw]
    dsimp only [s3]; simp only [Frame.set_slots, ↓reduceIte, hhi2, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    have hlt1 : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt x (by decide)
    have hlt2 : x / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (two_pow_64 ▸ hx)
    have h32 := two_pow_32; have h64 := two_pow_64
    have hdivmod := Nat.div_add_mod x (2 ^ 32)
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hlt2]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hmod0 : x % 2 ^ 32 = 0
      · simp [hmod0]
        by_cases hdiv0 : x / 2 ^ 32 = 0
        · omega
        · have h1 : (2 ^ 64 - x) % 2 ^ 64 / 2 ^ 32 = 2 ^ 32 - x / 2 ^ 32 := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
      · simp [hmod0]
        have h1 : (2 ^ 64 - x) % 2 ^ 64 / 2 ^ 32 = 2 ^ 32 - 1 - x / 2 ^ 32 := by omega
        rw [h1]
        by_cases hdiv0 : x / 2 ^ 32 = 0
        · simp [hdiv0]
        · have h2 : (2 ^ 32 - 1 - x / 2 ^ 32) % 2 ^ 32 = 2 ^ 32 - 1 - x / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
          have h3 : (2 ^ 32 - x / 2 ^ 32) % 2 ^ 32 = 2 ^ 32 - x / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
          rw [h2]; simp [h3]; omega

private theorem slt32_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) =
      decide ((if a < 2 ^ 31 then (a : Int) else (a : Int) - 2 ^ 32) <
        if b < 2 ^ 31 then (b : Int) else (b : Int) - 2 ^ 32) := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases ha' : a < 2 ^ 31 <;> by_cases hb' : b < 2 ^ 31 <;> simp [ha', hb'] <;> omega

/-- `binWideCmpCode` computes a 64-bit comparison into slot `t`, writing only `t` and slots at
or above `alloc.nextSlot`. -/
private theorem binWideCmp_eq_ne {ctx : Flat.Ctx 32} {t n0 n1 : Nat} {op : BinOp} {ty : Scalar}
    {alo ahi blo bhi : Flat.Operand} {st : Flat.State 32} {x y : Nat} {v : Val}
    (hop : op = .eq ∨ op = .ne)
    (hn0' : ∀ m ∈ operandSlots ahi, m ≠ n0)
    (hn0''' : ∀ m ∈ operandSlots bhi, m ≠ n0)
    (hn : n0 ≠ n1) (hn0_lt : ∀ k < n0, k ≠ t → k ≠ n0 ∧ k ≠ n1)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (x % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (x / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (y % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (y / 2 ^ 32))
    (hxt : x % 2 ^ 32 < 2 ^ 32 ∧ x / 2 ^ 32 < 2 ^ 32)
    (hyt : y % 2 ^ 32 < 2 ^ 32 ∧ y / 2 ^ 32 < 2 ^ 32)
    (h : op.apply ⟨32, Or.inl rfl⟩ ty x y = some v) (hty : ty = .u64 ∨ ty = .i64) :
    let elemOp : Flat.BinOp := if op = .eq then .eq else .ne
    let combOp : Flat.BinOp := if op = .eq then .band else .bor
    ∃ st',
      Reaches ctx (seqs [.bin n0 elemOp alo blo, .bin n1 elemOp ahi bhi,
          .bin t combOp (.slot n0) (.slot n1)]) st st' ∧
        (∀ k < n0, k ≠ t → st'.frame.slots k = st.frame.slots k) ∧
          st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧
            st'.world = st.world ∧ st'.cost = st.cost ∧
              v = .scalar .bool (valNumber v) ∧ valNumber v < 2 ∧
                st'.frame.slots t = BitVec.ofNat 32 (valNumber v) := by
  intro elemOp combOp
  let st1 := st.frame.set n0 (elemOp.eval (alo.eval st.frame) (blo.eval st.frame))
  let st2 := st1.set n1 (elemOp.eval (ahi.eval st1) (bhi.eval st1))
  let st3 := st2.set t (combOp.eval (st2.slots n0) (st2.slots n1))
  have reach : Reaches ctx (seqs [.bin n0 elemOp alo blo, .bin n1 elemOp ahi bhi,
      .bin t combOp (.slot n0) (.slot n1)]) st { st with frame := st3 } :=
    Reaches.of_execPure (by simp only [execPure, seqs, Option.bind_some]; rfl)
  have hlo_ne : x % 2 ^ 32 ≠ y % 2 ^ 32 →
      BitVec.ofNat 32 (x % 2 ^ 32) ≠ BitVec.ofNat 32 (y % 2 ^ 32) := by
    intro hne eq; have := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxt.1, Nat.mod_eq_of_lt hyt.1] at this; exact hne this
  have hhi_ne : x / 2 ^ 32 ≠ y / 2 ^ 32 →
      BitVec.ofNat 32 (x / 2 ^ 32) ≠ BitVec.ofNat 32 (y / 2 ^ 32) := by
    intro hne eq; have := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxt.2, Nat.mod_eq_of_lt hyt.2] at this; exact hne this
  rcases hop with rfl | rfl <;> rcases hty with rfl | rfl <;>
    simp only [BinOp.apply, BinOp.applyNat, Scalar.signed, Bool.false_and,
      Bool.true_and, BinOp.isSigned, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  all_goals
    subst h
    refine ⟨{ st with frame := st3 }, reach, fun k hk ht => ?_, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [valNumber]; split <;> omega, ?_⟩
    · obtain ⟨h0, h1⟩ := hn0_lt k hk ht
      simp [st3, st2, st1, Frame.set_slots, ht, h0, h1]
    · simp only [st3, st2, st1, Frame.set_slots, ↓reduceIte, hn,
        eval_set_ne _ _ _ hn0', eval_set_ne _ _ _ hn0''',
        elemOp, combOp, ↓reduceIte, reduceCtorEq, Flat.BinOp.eval,
        halo, hblo, hahi, hbhi, valNumber]
      apply BitVec.eq_of_toNat_eq
      by_cases hxy : x = y
      · subst hxy; simp [BitVec.toNat_ofNat]
      · have : x % 2 ^ 32 ≠ y % 2 ^ 32 ∨ x / 2 ^ 32 ≠ y / 2 ^ 32 := by omega
        rcases this with hne | hne
        · have hneq := hlo_ne hne
          by_cases hhi : BitVec.ofNat 32 (x / 2 ^ 32) = BitVec.ofNat 32 (y / 2 ^ 32) <;>
            simp [hxy, hneq, hhi] <;> decide
        · have hneq := hhi_ne hne
          by_cases hlo : BitVec.ofNat 32 (x % 2 ^ 32) = BitVec.ofNat 32 (y % 2 ^ 32) <;>
            simp [hxy, hneq, hlo] <;> decide

private theorem binWideCmp_lt_le {ctx : Flat.Ctx 32} {t n0 n1 n2 : Nat} {op : BinOp} {ty : Scalar}
    {alo ahi blo bhi : Flat.Operand} {st : Flat.State 32} {x y : Nat} {v : Val}
    (hop : op = .lt ∨ op = .le)
    (halo0 : ∀ m ∈ operandSlots alo, m ≠ n0) (halo1 : ∀ m ∈ operandSlots alo, m ≠ n1)
    (hahi0 : ∀ m ∈ operandSlots ahi, m ≠ n0)
    (hblo0 : ∀ m ∈ operandSlots blo, m ≠ n0) (hblo1 : ∀ m ∈ operandSlots blo, m ≠ n1)
    (hbhi0 : ∀ m ∈ operandSlots bhi, m ≠ n0)
    (hn01 : n0 ≠ n1) (hn02 : n0 ≠ n2) (hn12 : n1 ≠ n2)
    (hn_lt : ∀ k < n0, k ≠ t → k ≠ n0 ∧ k ≠ n1 ∧ k ≠ n2)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (x % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (x / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (y % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (y / 2 ^ 32))
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hxt : x % 2 ^ 32 < 2 ^ 32 ∧ x / 2 ^ 32 < 2 ^ 32)
    (hyt : y % 2 ^ 32 < 2 ^ 32 ∧ y / 2 ^ 32 < 2 ^ 32)
    (h : op.apply ⟨32, Or.inl rfl⟩ ty x y = some v) (hty : ty = .u64 ∨ ty = .i64) :
    let hiOp : Flat.BinOp := if ty.signed then .slt else .ult
    let loOp : Flat.BinOp := if op = .lt then .ult else .ule
    ∃ st',
      Reaches ctx (seqs [.bin n0 hiOp ahi bhi, .bin n1 .eq ahi bhi, .bin n2 loOp alo blo,
          .bin n1 .band (.slot n1) (.slot n2), .bin t .bor (.slot n0) (.slot n1)]) st st' ∧
        (∀ k < n0, k ≠ t → st'.frame.slots k = st.frame.slots k) ∧
          st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧
            st'.world = st.world ∧ st'.cost = st.cost ∧
              v = .scalar .bool (valNumber v) ∧ valNumber v < 2 ∧
                st'.frame.slots t = BitVec.ofNat 32 (valNumber v) := by
  intro hiOp loOp
  let st1 := st.frame.set n0 (hiOp.eval (ahi.eval st.frame) (bhi.eval st.frame))
  let st2 := st1.set n1 (Flat.BinOp.eq.eval (ahi.eval st1) (bhi.eval st1))
  let st3 := st2.set n2 (loOp.eval (alo.eval st2) (blo.eval st2))
  let st4 := st3.set n1 (Flat.BinOp.band.eval (st3.slots n1) (st3.slots n2))
  let st5 := st4.set t (Flat.BinOp.bor.eval (st4.slots n0) (st4.slots n1))
  have reach : Reaches ctx (seqs [.bin n0 hiOp ahi bhi, .bin n1 .eq ahi bhi, .bin n2 loOp alo blo,
      .bin n1 .band (.slot n1) (.slot n2), .bin t .bor (.slot n0) (.slot n1)]) st
      { st with frame := st5 } :=
    Reaches.of_execPure (by simp only [execPure, seqs, Option.bind_some]; rfl)
  have heq_hi : (BitVec.ofNat 32 (x / 2 ^ 32) = BitVec.ofNat 32 (y / 2 ^ 32)) ↔
      (x / 2 ^ 32 = y / 2 ^ 32) := by
    constructor <;> intro eq
    · have := congrArg BitVec.toNat eq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxt.2, Nat.mod_eq_of_lt hyt.2] using this
    · simp [eq]
  have hlt_hi : ((BitVec.ofNat 32 (x / 2 ^ 32)).toNat < (BitVec.ofNat 32 (y / 2 ^ 32)).toNat) ↔
      (x / 2 ^ 32 < y / 2 ^ 32) := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxt.2, Nat.mod_eq_of_lt hyt.2]
  have hlt_lo : ((BitVec.ofNat 32 (x % 2 ^ 32)).toNat < (BitVec.ofNat 32 (y % 2 ^ 32)).toNat) ↔
      (x % 2 ^ 32 < y % 2 ^ 32) := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxt.1, Nat.mod_eq_of_lt hyt.1]
  have hle_lo : ((BitVec.ofNat 32 (x % 2 ^ 32)).toNat ≤ (BitVec.ofNat 32 (y % 2 ^ 32)).toNat) ↔
      (x % 2 ^ 32 ≤ y % 2 ^ 32) := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxt.1, Nat.mod_eq_of_lt hyt.1]
  have htoInt64 (z : Nat) (hz : z < 2 ^ 64) :
      Scalar.i64.toInt ⟨32, Or.inl rfl⟩ z = if z < 2 ^ 63 then (z : Int) else (z : Int) - 2 ^ 64 := by
    have hsz : Scalar.size ⟨32, Or.inl rfl⟩ .i64 = 2 ^ 64 := rfl
    simp only [Scalar.toInt, Scalar.signed, hsz]; by_cases h' : z < 2 ^ 63
    · have hnot : ¬ (2 ^ 64 ≤ 2 * z) := by omega
      simp [h', hnot]
    · have hle' : 2 ^ 64 ≤ 2 * z := by omega
      simp [h', hle']
  have hv : v = .scalar .bool (valNumber v) ∧ valNumber v < 2 := by
    rcases hop with rfl | rfl <;> rcases hty with rfl | rfl <;>
      simp only [BinOp.apply, BinOp.applyNat, BinOp.applySigned, Scalar.signed, BinOp.isSigned,
        Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h <;>
      subst h <;> exact ⟨rfl, by simp only [valNumber, Val.bool]; split <;> omega⟩
  refine ⟨{ st with frame := st5 }, reach, fun k hk ht => ?_, rfl, rfl, rfl, rfl, hv.1, hv.2, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hn_lt k hk ht
    simp [st5, st4, st3, st2, st1, Frame.set_slots, ht, h0, h1, h2]
  · simp only [st5, st4, st3, st2, st1, Frame.set_slots, ↓reduceIte, hn01, hn02, hn12,
      eval_set_ne _ _ _ hahi0, eval_set_ne _ _ _ hbhi0,
      eval_set_ne _ _ _ halo1, eval_set_ne _ _ _ halo0,
      eval_set_ne _ _ _ hblo1, eval_set_ne _ _ _ hblo0,
      halo, hblo, hahi, hbhi]
    have hdx := Nat.div_add_mod x (2 ^ 32); have hdy := Nat.div_add_mod y (2 ^ 32)
    rcases hop with rfl | rfl <;> rcases hty with rfl | rfl <;>
      simp only [BinOp.apply, BinOp.applyNat, BinOp.applySigned, Scalar.signed, BinOp.isSigned,
        Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h <;>
      subst h <;>
      simp only [hiOp, loOp, Scalar.signed, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Flat.BinOp.eval, valNumber, Val.bool] <;>
      apply BitVec.eq_of_toNat_eq
    · by_cases h1 : x / 2 ^ 32 < y / 2 ^ 32 <;> by_cases h2 : x / 2 ^ 32 = y / 2 ^ 32 <;>
        by_cases h3 : x % 2 ^ 32 < y % 2 ^ 32 <;> by_cases h4 : x < y
      all_goals try omega
      all_goals (simp only [heq_hi, hlt_hi, hlt_lo]; simp [h1, h2, h3, h4] <;> decide)
    · rw [htoInt64 x hx, htoInt64 y hy]
      simp only [slt32_iff hxt.2 hyt.2, heq_hi, hlt_lo]
      by_cases h1 : (if x / 2 ^ 32 < 2 ^ 31 then ((x / 2 ^ 32 : Nat) : Int) else ((x / 2 ^ 32 : Nat) : Int) - 2 ^ 32) <
          if y / 2 ^ 32 < 2 ^ 31 then ((y / 2 ^ 32 : Nat) : Int) else ((y / 2 ^ 32 : Nat) : Int) - 2 ^ 32 <;>
        by_cases h2 : x / 2 ^ 32 = y / 2 ^ 32 <;>
        by_cases h3 : x % 2 ^ 32 < y % 2 ^ 32 <;>
        by_cases hs : (if x < 2 ^ 63 then (x : Int) else (x : Int) - 2 ^ 64) <
          if y < 2 ^ 63 then (y : Int) else (y : Int) - 2 ^ 64
      all_goals
        first | omega | (simp only [h1, h2, h3, hs, Int.lt_irrefl, decide_true, decide_false, ↓reduceIte]; decide)
    · by_cases h1 : x / 2 ^ 32 < y / 2 ^ 32 <;> by_cases h2 : x / 2 ^ 32 = y / 2 ^ 32 <;>
        by_cases h3 : x % 2 ^ 32 ≤ y % 2 ^ 32 <;> by_cases h4 : x ≤ y
      all_goals try omega
      all_goals (simp only [heq_hi, hlt_hi, hle_lo]; simp [h1, h2, h3, h4] <;> decide)
    · rw [htoInt64 x hx, htoInt64 y hy]
      simp only [slt32_iff hxt.2 hyt.2, heq_hi, hle_lo]
      by_cases h1 : (if x / 2 ^ 32 < 2 ^ 31 then ((x / 2 ^ 32 : Nat) : Int) else ((x / 2 ^ 32 : Nat) : Int) - 2 ^ 32) <
          if y / 2 ^ 32 < 2 ^ 31 then ((y / 2 ^ 32 : Nat) : Int) else ((y / 2 ^ 32 : Nat) : Int) - 2 ^ 32 <;>
        by_cases h2 : x / 2 ^ 32 = y / 2 ^ 32 <;>
        by_cases h3 : x % 2 ^ 32 ≤ y % 2 ^ 32 <;>
        by_cases hs : (if x < 2 ^ 63 then (x : Int) else (x : Int) - 2 ^ 64) ≤
          if y < 2 ^ 63 then (y : Int) else (y : Int) - 2 ^ 64
      all_goals
        first | omega | (simp only [h1, h2, h3, hs, Int.lt_irrefl, decide_true, decide_false, ↓reduceIte]; decide)

public theorem binWideCmpCode_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : BinOp} {ty : Scalar} {t : Nat} {alo ahi blo bhi : Flat.Operand} {st : Flat.State 32}
    {x y : Nat} {v : Val}
    (lowered : binWideCmpCode op ty t alo ahi blo bhi alloc = .ok (code, after))
    (aloBelow : ∀ n ∈ operandSlots alo, n < alloc.nextSlot)
    (ahiBelow : ∀ n ∈ operandSlots ahi, n < alloc.nextSlot)
    (bloBelow : ∀ n ∈ operandSlots blo, n < alloc.nextSlot)
    (bhiBelow : ∀ n ∈ operandSlots bhi, n < alloc.nextSlot)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (x % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (x / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (y % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (y / 2 ^ 32))
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : op.apply ⟨32, Or.inl rfl⟩ ty x y = some v) (hty : ty = .u64 ∨ ty = .i64) :
    ∃ st',
      alloc.nextSlot ≤ after.nextSlot ∧
        after.work = alloc.work ∧
          Reaches ctx code st st' ∧
            (∀ k < alloc.nextSlot, k ≠ t → st'.frame.slots k = st.frame.slots k) ∧
              st'.frame.dataAddr = st.frame.dataAddr ∧
                st'.mem = st.mem ∧
                  st'.world = st.world ∧
                    st'.cost = st.cost ∧
                      v = .scalar .bool (valNumber v) ∧
                        valNumber v < 2 ∧
                          st'.frame.slots t = BitVec.ofNat 32 (valNumber v) := by
  simp only [binWideCmpCode, M.bind_ok, freshSlot_ok] at lowered
  obtain ⟨u, a₁, ⟨rfl, rfl⟩, v', a₂, ⟨rfl, rfl⟩, w', a₃, ⟨rfl, rfl⟩, rest⟩ := lowered
  let n0 := alloc.nextSlot; let n1 := alloc.nextSlot + 1; let n2 := alloc.nextSlot + 1 + 1
  have h64 := two_pow_64
  have hxt : x % 2 ^ 32 < 2 ^ 32 ∧ x / 2 ^ 32 < 2 ^ 32 :=
    ⟨Nat.mod_lt x (by decide), Nat.div_lt_of_lt_mul (h64 ▸ hx)⟩
  have hyt : y % 2 ^ 32 < 2 ^ 32 ∧ y / 2 ^ 32 < 2 ^ 32 :=
    ⟨Nat.mod_lt y (by decide), Nat.div_lt_of_lt_mul (h64 ▸ hy)⟩
  have halo_ne : ∀ k, alloc.nextSlot ≤ k → ∀ m ∈ operandSlots alo, m ≠ k :=
    fun k hk m hm => by have := aloBelow m hm; omega
  have hahi_ne : ∀ k, alloc.nextSlot ≤ k → ∀ m ∈ operandSlots ahi, m ≠ k :=
    fun k hk m hm => by have := ahiBelow m hm; omega
  have hblo_ne : ∀ k, alloc.nextSlot ≤ k → ∀ m ∈ operandSlots blo, m ≠ k :=
    fun k hk m hm => by have := bloBelow m hm; omega
  have hbhi_ne : ∀ k, alloc.nextSlot ≤ k → ∀ m ∈ operandSlots bhi, m ≠ k :=
    fun k hk m hm => by have := bhiBelow m hm; omega
  cases op <;> simp only [M.pure_ok, M.refuse_ok] at rest
  case eq | ne =>
    obtain ⟨rfl, rfl⟩ := rest
    obtain ⟨st', reach, hpre, hda, hmem, hw, hc, hv, hlt, ht⟩ :=
      binWideCmp_eq_ne (ctx := ctx) (t := t) (n0 := n0) (n1 := n1)
        (by first | exact .inl rfl | exact .inr rfl)
        (hahi_ne n0 (by omega)) (hbhi_ne n0 (by omega))
        (by omega) (fun k hk _ => ⟨by omega, by omega⟩) halo hahi hblo hbhi hxt hyt h hty
    exact ⟨st', by dsimp; omega, rfl, reach, hpre, hda, hmem, hw, hc, hv, hlt, ht⟩
  case lt | le =>
    obtain ⟨rfl, rfl⟩ := rest
    obtain ⟨st', reach, hpre, hda, hmem, hw, hc, hv, hlt, ht⟩ :=
      binWideCmp_lt_le (ctx := ctx) (t := t) (n0 := n0) (n1 := n1) (n2 := n2)
        (by first | exact .inl rfl | exact .inr rfl)
        (halo_ne n0 (by omega)) (halo_ne n1 (by omega)) (hahi_ne n0 (by omega))
        (hblo_ne n0 (by omega)) (hblo_ne n1 (by omega)) (hbhi_ne n0 (by omega))
        (by omega) (by omega) (by omega) (fun k hk _ => ⟨by omega, by omega, by omega⟩)
        halo hahi hblo hbhi hx hy hxt hyt h hty
    exact ⟨st', by dsimp; omega, rfl, reach, hpre, hda, hmem, hw, hc, hv, hlt, ht⟩

private theorem two_mul_or_one (k : Nat) : (2 * k) ||| 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_or]
    simp only [Nat.testBit_succ, Nat.testBit_zero, show (1 : Nat) / 2 = 0 by decide,
      Nat.zero_testBit, Bool.or_false, Nat.mul_div_right k (by omega : 0 < 2),
      Nat.mul_add_div (by omega : 0 < 2), Nat.add_zero]

private theorem shl1_only (a : Nat) :
    Flat.BinOp.shl.eval (BitVec.ofNat 32 (a % 2 ^ 32)) 1#32 =
      BitVec.ofNat 32 ((2 * a) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ham : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [Flat.BinOp.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ham, show (1 : Nat) % 2 ^ 32 = 1 by decide, Nat.shiftLeft_eq, Nat.pow_one]
  omega

private theorem two_mul_mod_or_one (a : Nat) : (2 * a % 2 ^ 32) ||| 1 = (2 * a + 1) % 2 ^ 32 := by
  rw [show 2 * a % 2 ^ 32 = 2 * (a % 2 ^ 31) by omega, two_mul_or_one]; omega

private theorem shl1_lo {a b : Nat} (hb : b < 2) :
    Flat.BinOp.bor.eval (Flat.BinOp.shl.eval (BitVec.ofNat 32 (a % 2 ^ 32)) 1#32) (BitVec.ofNat 32 b) =
      BitVec.ofNat 32 ((2 * a + b) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ham : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [Flat.BinOp.eval, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ham, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    show (1 : Nat) % 2 ^ 32 = 1 by decide, Nat.shiftLeft_eq, Nat.pow_one]
  have hlo : (a % 2 ^ 32) * 2 % 2 ^ 32 = 2 * (a % 2 ^ 31) := by omega
  rw [hlo]
  by_cases hb0 : b = 0
  · subst hb0; simp; omega
  · have hb1 : b = 1 := by omega
    subst hb1; rw [two_mul_or_one]; omega

private theorem shl1_hi {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2) :
    Flat.BinOp.bor.eval (Flat.BinOp.shl.eval (BitVec.ofNat 32 (a / 2 ^ 32)) 1#32)
      (Flat.BinOp.shr.eval (BitVec.ofNat 32 (a % 2 ^ 32)) 31#32) =
      BitVec.ofNat 32 ((2 * a + b) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ha1 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha2 : a / 2 ^ 32 < 2 ^ 32 := by omega
  simp only [Flat.BinOp.eval, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
    show (1 : Nat) % 2 ^ 32 = 1 by decide, show (31 : Nat) % 2 ^ 32 = 31 by decide,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.shiftRight_eq_div_pow]
  have h1 : (a / 2 ^ 32) * 2 % 2 ^ 32 = 2 * (a / 2 ^ 32) := by omega
  have h2 : (a % 2 ^ 32) / 2 ^ 31 < 2 := by omega
  rw [h1]
  by_cases hb0 : (a % 2 ^ 32) / 2 ^ 31 = 0
  · rw [hb0]; simp; omega
  · have hb1 : (a % 2 ^ 32) / 2 ^ 31 = 1 := by omega
    rw [hb1, two_mul_or_one]; omega

private theorem udiv64_step_math {x y k : Nat} (hk : k < 64) (hx : x < 2 ^ 64) (hy : 0 < y)
    (hy64 : y < 2 ^ 64) :
    let q := (x / 2 ^ (64 - k)) / y
    let r := (x / 2 ^ (64 - k)) % y
    let topX := ((x * 2 ^ k) % 2 ^ 64) / 2 ^ 63
    let r' := 2 * r + topX
    r < 2 ^ 63 ∧ q < 2 ^ 63 ∧ r' < 2 ^ 64 ∧
      (if y ≤ r' then r' - y else r') = (x / 2 ^ (64 - (k + 1))) % y ∧
      (if y ≤ r' then 2 * q + 1 else 2 * q) = (x / 2 ^ (64 - (k + 1))) / y ∧
      ((x * 2 ^ k) % 2 ^ 64 * 2) % 2 ^ 64 = (x * 2 ^ (k + 1)) % 2 ^ 64 := by
  have h1 : 2 ^ (64 - k) = 2 * 2 ^ (63 - k) := by
    rw [show 64 - k = (63 - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h64 : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have h63 : 2 ^ 63 = 2 ^ k * 2 ^ (63 - k) := by
    rw [← Nat.pow_add, show k + (63 - k) = 63 by omega]
  have hdiv : x / 2 ^ (64 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← h64]; exact hx
  have hpowk : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  have hrlt : (x / 2 ^ (64 - k)) % y ≤ x / 2 ^ (64 - k) := Nat.mod_le _ _
  have hqlt : (x / 2 ^ (64 - k)) / y ≤ x / 2 ^ (64 - k) := Nat.div_le_self _ _
  have htop : ((x * 2 ^ k) % 2 ^ 64) / 2 ^ 63 = (x / 2 ^ (63 - k)) % 2 := by
    have hmul : x * 2 ^ k = (x / 2 ^ (64 - k)) * 2 ^ 64 + (x % 2 ^ (64 - k)) * 2 ^ k := by
      calc x * 2 ^ k
        _ = (2 ^ (64 - k) * (x / 2 ^ (64 - k)) + x % 2 ^ (64 - k)) * 2 ^ k := by rw [Nat.div_add_mod]
        _ = (x / 2 ^ (64 - k)) * (2 ^ k * 2 ^ (64 - k)) + (x % 2 ^ (64 - k)) * 2 ^ k := by
            rw [Nat.add_mul, Nat.mul_comm (2 ^ (64 - k)) (x / 2 ^ (64 - k)),
              Nat.mul_assoc, Nat.mul_comm (2 ^ (64 - k)) (2 ^ k)]
        _ = (x / 2 ^ (64 - k)) * 2 ^ 64 + (x % 2 ^ (64 - k)) * 2 ^ k := by rw [← h64]
    have hmod_lt : (x % 2 ^ (64 - k)) * 2 ^ k < 2 ^ 64 := by
      calc (x % 2 ^ (64 - k)) * 2 ^ k
        _ < 2 ^ (64 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
        _ = 2 ^ 64 := by rw [Nat.mul_comm, ← h64]
    rw [hmul, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hmod_lt]
    rw [h63, Nat.mul_comm (2 ^ k) (2 ^ (63 - k)), Nat.mul_div_mul_right _ _ (Nat.pow_pos (by omega : 0 < 2))]
    have hmod2 : (x % (2 * 2 ^ (63 - k))) / 2 ^ (63 - k) = (x / 2 ^ (63 - k)) % 2 := by
      have hd := Nat.div_add_mod x (2 ^ (63 - k))
      have h2 := Nat.div_add_mod (x / 2 ^ (63 - k)) 2
      have hlt_rem : ((x / 2 ^ (63 - k)) % 2) * 2 ^ (63 - k) + x % 2 ^ (63 - k) < 2 * 2 ^ (63 - k) := by
        have hlt_m1 := Nat.mod_lt (x / 2 ^ (63 - k)) (by omega : 0 < 2)
        have hlt_m2 := Nat.mod_lt x (Nat.pow_pos (by omega) : 0 < 2 ^ (63 - k))
        by_cases h0 : (x / 2 ^ (63 - k)) % 2 = 0
        · rw [h0]; simp; omega
        · have h1' : (x / 2 ^ (63 - k)) % 2 = 1 := by omega
          rw [h1']; simp; omega
      have hdecomp : x = (2 * 2 ^ (63 - k)) * (x / 2 ^ (63 - k) / 2) +
          ((x / 2 ^ (63 - k) % 2) * 2 ^ (63 - k) + x % 2 ^ (63 - k)) := by
        calc x
          _ = 2 ^ (63 - k) * (2 * (x / 2 ^ (63 - k) / 2) + x / 2 ^ (63 - k) % 2) + x % 2 ^ (63 - k) := by
              rw [h2, hd]
          _ = (2 * 2 ^ (63 - k)) * (x / 2 ^ (63 - k) / 2) +
              ((x / 2 ^ (63 - k) % 2) * 2 ^ (63 - k) + x % 2 ^ (63 - k)) := by
              rw [Nat.mul_add, Nat.mul_left_comm (2 ^ (63 - k)) 2, Nat.mul_comm (2 ^ (63 - k)) (x / 2 ^ (63 - k) % 2),
                Nat.add_assoc, Nat.mul_assoc]
      calc (x % (2 * 2 ^ (63 - k))) / 2 ^ (63 - k)
        _ = ((2 * 2 ^ (63 - k) * (x / 2 ^ (63 - k) / 2) +
              (x / 2 ^ (63 - k) % 2 * 2 ^ (63 - k) + x % 2 ^ (63 - k))) % (2 * 2 ^ (63 - k))) /
              2 ^ (63 - k) := by rw [← hdecomp]
        _ = (x / 2 ^ (63 - k) % 2 * 2 ^ (63 - k) + x % 2 ^ (63 - k)) / 2 ^ (63 - k) := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
        _ = (x / 2 ^ (63 - k)) % 2 := by
            rw [Nat.mul_comm (x / 2 ^ (63 - k) % 2) (2 ^ (63 - k)),
              Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by omega))),
              Nat.add_zero]
    rw [h1, hmod2]
  have htop_lt : ((x * 2 ^ k) % 2 ^ 64) / 2 ^ 63 < 2 := by
    rw [htop]; exact Nat.mod_lt _ (by omega)
  have hr_next : 2 * ((x / 2 ^ (64 - k)) % y) + (x / 2 ^ (63 - k)) % 2 < 2 * y := by
    have := Nat.mod_lt (x / 2 ^ (64 - k)) hy
    have := Nat.mod_lt (x / 2 ^ (63 - k)) (by omega : 0 < 2)
    omega
  have hstep_eq : x / 2 ^ (64 - (k + 1)) = 2 * (x / 2 ^ (64 - k)) + (x / 2 ^ (63 - k)) % 2 := by
    rw [show 64 - (k + 1) = 63 - k by omega]
    have hdiv2 : x / 2 ^ (64 - k) = (x / 2 ^ (63 - k)) / 2 := by
      rw [h1, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hdiv2, Nat.div_add_mod]
  refine ⟨by omega, by omega, by rw [htop]; omega, ?_, ?_, ?_⟩
  · rw [htop, hstep_eq]
    have hd := Nat.div_add_mod (x / 2 ^ (64 - k)) y
    have h2r : 2 * (x / 2 ^ (64 - k)) + x / 2 ^ (63 - k) % 2 =
        (2 * (x / 2 ^ (64 - k) / y)) * y + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) := by
      calc 2 * (x / 2 ^ (64 - k)) + x / 2 ^ (63 - k) % 2
        _ = 2 * (y * (x / 2 ^ (64 - k) / y) + x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 := by rw [hd]
        _ = (2 * (x / 2 ^ (64 - k) / y)) * y + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) := by
            rw [Nat.mul_add, Nat.mul_comm y _, Nat.mul_assoc, Nat.add_assoc]
    rw [h2r, Nat.mul_add_mod_self_right]
    by_cases hle : y ≤ 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2
    · rw [if_pos hle]
      have hlt_sub : 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 - y < y := by omega
      have hsub : 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 =
          y * 1 + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 - y) := by omega
      calc 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 - y
        _ = (y * 1 + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 - y)) % y := by
            rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt_sub]
        _ = (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) % y := by rw [← hsub]
    · rw [if_neg hle]
      have hlt_no : 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 < y := by omega
      exact (Nat.mod_eq_of_lt hlt_no).symm
  · rw [htop, hstep_eq]
    have hd := Nat.div_add_mod (x / 2 ^ (64 - k)) y
    have h2r : 2 * (x / 2 ^ (64 - k)) + x / 2 ^ (63 - k) % 2 =
        (2 * (x / 2 ^ (64 - k) / y)) * y + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) := by
      calc 2 * (x / 2 ^ (64 - k)) + x / 2 ^ (63 - k) % 2
        _ = 2 * (y * (x / 2 ^ (64 - k) / y) + x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 := by rw [hd]
        _ = (2 * (x / 2 ^ (64 - k) / y)) * y + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) := by
            rw [Nat.mul_add, Nat.mul_comm y _, Nat.mul_assoc, Nat.add_assoc]
    rw [h2r, Nat.mul_comm (_ * _) y, Nat.mul_add_div hy]
    by_cases hle : y ≤ 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2
    · rw [if_pos hle]
      have hdiv1 : (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) / y = 1 := by
        rw [Nat.div_eq_iff (by omega)]; omega
      omega
    · rw [if_neg hle]
      have hdiv0 : (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) / y = 0 :=
        Nat.div_eq_of_lt (by omega)
      omega
  · rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ]

/-- `udiv64Code` divides 64-bit `(alo, ahi)` by `(blo, bhi)` in 64 iterations, charging 64 cost. -/
private theorem udiv64_ge_eval {y r' : Nat} (hy : y < 2 ^ 64) (hr'lt : r' < 2 ^ 64) :
    Flat.BinOp.bor.eval
      (Flat.BinOp.ult.eval (BitVec.ofNat 32 (y / 2 ^ 32)) (BitVec.ofNat 32 (r' / 2 ^ 32)))
      (Flat.BinOp.band.eval
        (Flat.BinOp.eq.eval (BitVec.ofNat 32 (y / 2 ^ 32)) (BitVec.ofNat 32 (r' / 2 ^ 32)))
        (Flat.BinOp.ule.eval (BitVec.ofNat 32 (y % 2 ^ 32)) (BitVec.ofNat 32 (r' % 2 ^ 32)))) =
      BitVec.ofNat 32 (if y ≤ r' then 1 else 0) := by
  have h64 := two_pow_64
  simp only [Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  have hy1 : y % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hy2 : y / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hy)
  have hr1 : r' % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hr2 : r' / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hr'lt)
  have hdy := Nat.div_add_mod y (2 ^ 32)
  have hdr := Nat.div_add_mod r' (2 ^ 32)
  have heq_hi : (BitVec.ofNat 32 (y / 2 ^ 32) = BitVec.ofNat 32 (r' / 2 ^ 32)) ↔
      (y / 2 ^ 32 = r' / 2 ^ 32) := by
    constructor <;> intro e
    · have := congrArg BitVec.toNat e
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy2, Nat.mod_eq_of_lt hr2] using this
    · simp [e]
  simp only [BitVec.ult, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy1,
    Nat.mod_eq_of_lt hy2, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2, heq_hi]
  by_cases h1 : y / 2 ^ 32 < r' / 2 ^ 32 <;> by_cases h2 : y / 2 ^ 32 = r' / 2 ^ 32 <;>
    by_cases h3 : y % 2 ^ 32 ≤ r' % 2 ^ 32 <;> by_cases h4 : y ≤ r'
  all_goals first
  | omega
  | decide
  | (simp only [h1, h2, h3, h4, Nat.lt_irrefl, decide_eq_true_eq, decide_eq_false_iff_not, ↓reduceIte]; decide)

private theorem udiv64_sub_lo {y r' : Nat} (hle : y ≤ r') :
    BitVec.ofNat 32 (r' % 2 ^ 32) - BitVec.ofNat 32 (y % 2 ^ 32) =
      BitVec.ofNat 32 ((r' - y) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hr1 : r' % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hy1 : y % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hy1]
  have hdr := Nat.div_add_mod r' (2 ^ 32)
  have hdy := Nat.div_add_mod y (2 ^ 32)
  have hdm := Nat.div_add_mod (r' - y) (2 ^ 32)
  have hmod_lt : (r' - y) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  by_cases hbrw : r' % 2 ^ 32 < y % 2 ^ 32
  · have h1 : 2 ^ 32 - y % 2 ^ 32 + r' % 2 ^ 32 < 2 ^ 32 := by omega
    have hle_hi : y / 2 ^ 32 < r' / 2 ^ 32 := by omega
    have hmul : 2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + 2 ^ 32 + 2 ^ 32 * (y / 2 ^ 32) =
        2 ^ 32 * (r' / 2 ^ 32) := by
      rw [← Nat.mul_succ, ← Nat.mul_add]; congr 1; omega
    have hsub_eq : r' - y = 2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + (2 ^ 32 + r' % 2 ^ 32 - y % 2 ^ 32) := by
      have h1' : r' = 2 ^ 32 * (r' / 2 ^ 32) + r' % 2 ^ 32 := (Nat.div_add_mod r' (2 ^ 32)).symm
      have h2' : y = 2 ^ 32 * (y / 2 ^ 32) + y % 2 ^ 32 := (Nat.div_add_mod y (2 ^ 32)).symm
      have h3' : 2 ^ 32 * (r' / 2 ^ 32) = 2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + 2 ^ 32 + 2 ^ 32 * (y / 2 ^ 32) := hmul.symm
      calc r' - y
          = (2 ^ 32 * (r' / 2 ^ 32) + r' % 2 ^ 32) - (2 ^ 32 * (y / 2 ^ 32) + y % 2 ^ 32) := by
              rw [← h1', ← h2']
        _ = 2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + (2 ^ 32 + r' % 2 ^ 32 - y % 2 ^ 32) := by
              rw [h3']; omega
    have hlt : 2 ^ 32 + r' % 2 ^ 32 - y % 2 ^ 32 < 2 ^ 32 := by omega
    have h2 : (r' - y) % 2 ^ 32 = 2 ^ 32 + r' % 2 ^ 32 - y % 2 ^ 32 := by
      rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_eq_of_lt hlt]; omega
  · have h1 : 2 ^ 32 - y % 2 ^ 32 + r' % 2 ^ 32 = 2 ^ 32 + (r' % 2 ^ 32 - y % 2 ^ 32) := by omega
    have h2 : r' % 2 ^ 32 - y % 2 ^ 32 < 2 ^ 32 := by omega
    have h3 : (r' - y) % 2 ^ 32 = r' % 2 ^ 32 - y % 2 ^ 32 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt h2]

private theorem udiv64_sub_hi {y r' : Nat} (hy : y < 2 ^ 64) (hr'lt : r' < 2 ^ 64) (hle : y ≤ r') :
    (BitVec.ofNat 32 (r' / 2 ^ 32) - BitVec.ofNat 32 (y / 2 ^ 32)) -
        Flat.BinOp.ult.eval (BitVec.ofNat 32 (r' % 2 ^ 32)) (BitVec.ofNat 32 (y % 2 ^ 32)) =
      BitVec.ofNat 32 ((r' - y) / 2 ^ 32) := by
  have h64 := two_pow_64
  apply BitVec.eq_of_toNat_eq
  have hr1 : r' % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hr2 : r' / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hr'lt)
  have hy1 : y % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hy2 : y / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hy)
  have hdr := Nat.div_add_mod r' (2 ^ 32)
  have hdy := Nat.div_add_mod y (2 ^ 32)
  have hdm := Nat.div_add_mod (r' - y) (2 ^ 32)
  have hmod_lt : (r' - y) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [Flat.BinOp.eval, BitVec.ult]
  by_cases hbrw : r' % 2 ^ 32 < y % 2 ^ 32
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hy1, hbrw, ↓reduceIte,
      BitVec.toNat_sub, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hy2,
      show BitVec.toNat (1 : BitVec 32) = 1 by decide]
    have hle_hi : y / 2 ^ 32 < r' / 2 ^ 32 := by omega
    have hmod_sub : (2 ^ 32 - y / 2 ^ 32 + r' / 2 ^ 32) % 2 ^ 32 = r' / 2 ^ 32 - y / 2 ^ 32 := by
      rw [show 2 ^ 32 - y / 2 ^ 32 + r' / 2 ^ 32 = 2 ^ 32 + (r' / 2 ^ 32 - y / 2 ^ 32) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmod_sub2 : (2 ^ 32 - 1 + (r' / 2 ^ 32 - y / 2 ^ 32)) % 2 ^ 32 = r' / 2 ^ 32 - y / 2 ^ 32 - 1 := by
      rw [show 2 ^ 32 - 1 + (r' / 2 ^ 32 - y / 2 ^ 32) = 2 ^ 32 + (r' / 2 ^ 32 - y / 2 ^ 32 - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_sub, hmod_sub2, Nat.mod_eq_of_lt (by omega : (r' - y) / 2 ^ 32 < 2 ^ 32)]
    have hmul : 2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + 2 ^ 32 + 2 ^ 32 * (y / 2 ^ 32) =
        2 ^ 32 * (r' / 2 ^ 32) := by
      rw [← Nat.mul_succ, ← Nat.mul_add]; congr 1; omega
    omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hy1, hbrw, ↓reduceIte,
      BitVec.toNat_sub, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hy2,
      show BitVec.toNat (0 : BitVec 32) = 0 by decide]
    have hle_hi : y / 2 ^ 32 ≤ r' / 2 ^ 32 := by omega
    have hmod_sub : (2 ^ 32 - y / 2 ^ 32 + r' / 2 ^ 32) % 2 ^ 32 = r' / 2 ^ 32 - y / 2 ^ 32 := by
      rw [show 2 ^ 32 - y / 2 ^ 32 + r' / 2 ^ 32 = 2 ^ 32 + (r' / 2 ^ 32 - y / 2 ^ 32) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmod_sub2 : (2 ^ 32 - 0 + (r' / 2 ^ 32 - y / 2 ^ 32)) % 2 ^ 32 = r' / 2 ^ 32 - y / 2 ^ 32 := by
      rw [show 2 ^ 32 - 0 + (r' / 2 ^ 32 - y / 2 ^ 32) = 2 ^ 32 + (r' / 2 ^ 32 - y / 2 ^ 32) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_sub, hmod_sub2, Nat.mod_eq_of_lt (by omega : (r' - y) / 2 ^ 32 < 2 ^ 32)]
    have hmul : 2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32) + 2 ^ 32 * (y / 2 ^ 32) = 2 ^ 32 * (r' / 2 ^ 32) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

public theorem udiv64Code_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {alo ahi blo bhi : Flat.Operand} {qlo qhi rlo rhi : Nat} {st : Flat.State 32}
    {x y : Nat}
    (lowered : udiv64Code alo ahi blo bhi qlo qhi rlo rhi alloc = .ok (code, after))
    (qloLt : qlo < alloc.nextSlot) (qhiLt : qhi < alloc.nextSlot)
    (rloLt : rlo < alloc.nextSlot) (rhiLt : rhi < alloc.nextSlot)
    (qNe : qlo ≠ qhi) (rNe : rlo ≠ rhi)
    (qr1 : qlo ≠ rlo) (qr2 : qlo ≠ rhi) (qr3 : qhi ≠ rlo) (qr4 : qhi ≠ rhi)
    (qloNot : qlo ∉ operandSlots alo ∧ qlo ∉ operandSlots ahi ∧ qlo ∉ operandSlots blo ∧ qlo ∉ operandSlots bhi)
    (qhiNot : qhi ∉ operandSlots alo ∧ qhi ∉ operandSlots ahi ∧ qhi ∉ operandSlots blo ∧ qhi ∉ operandSlots bhi)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (x % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (x / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (y % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (y / 2 ^ 32))
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hy0 : 0 < y) :
    ∃ st',
      alloc.nextSlot ≤ after.nextSlot ∧
        after.work = alloc.work + 64 ∧
          Reaches ctx code st st' ∧
            (∀ k < alloc.nextSlot, k ≠ qlo → k ≠ qhi → k ≠ rlo → k ≠ rhi →
              st'.frame.slots k = st.frame.slots k) ∧
              st'.frame.dataAddr = st.frame.dataAddr ∧
                st'.mem = st.mem ∧
                  st'.world = st.world ∧
                    st'.cost = st.cost + 64 ∧
                      st'.frame.slots qlo = BitVec.ofNat 32 ((x / y) % 2 ^ 32) ∧
                        st'.frame.slots qhi = BitVec.ofNat 32 ((x / y) / 2 ^ 32) ∧
                          st'.frame.slots rlo = BitVec.ofNat 32 ((x % y) % 2 ^ 32) ∧
                            st'.frame.slots rhi = BitVec.ofNat 32 ((x % y) / 2 ^ 32) := by
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj lowered)
  let xlo := alloc.nextSlot
  let xhi := alloc.nextSlot + 1
  let cnt := alloc.nextSlot + 2
  let test := alloc.nextSlot + 3
  let topX := alloc.nextSlot + 4
  let t1 := alloc.nextSlot + 5
  let t2 := alloc.nextSlot + 6
  let ge := alloc.nextSlot + 7
  let eqHi := alloc.nextSlot + 8
  let leLo := alloc.nextSlot + 9
  let brw := alloc.nextSlot + 10
  have hafter_next : alloc.nextSlot ≤ after.nextSlot := by
    rw [← hafter]; dsimp [udiv64Code, Bind.bind, Pure.pure, freshSlot, addWork]; omega
  have hafter_work : after.work = alloc.work + 64 := by
    rw [← hafter]
  have h64 := two_pow_64; have h32 := two_pow_32
  have hblo_ne : ∀ (op : Flat.Operand) (s' : Flat.State 32),
      (∀ m ∈ operandSlots op, m < alloc.nextSlot) →
      (qlo ∉ operandSlots op ∧ qhi ∉ operandSlots op ∧ rlo ∉ operandSlots op ∧ rhi ∉ operandSlots op) →
      (∀ k < alloc.nextSlot, k ≠ qlo → k ≠ qhi → k ≠ rlo → k ≠ rhi →
        s'.frame.slots k = st.frame.slots k) →
      op.eval s'.frame = op.eval st.frame := by
    intro op s' hbelow hnot hpres'
    cases op with
    | imm v => rfl
    | slot m =>
      simp only [operandSlots, List.mem_singleton, ne_eq, not_false_eq_true] at hbelow hnot
      exact hpres' m (hbelow m rfl) (fun e => hnot.1 e.symm) (fun e => hnot.2.1 e.symm)
        (fun e => hnot.2.2.1 e.symm) (fun e => hnot.2.2.2 e.symm)
  -- Let's use `Reaches.mov` to initialize the 7 slots: xlo, xhi, qlo, qhi, rlo, rhi, cnt.
  let st1 := st.frame.set xlo (alo.eval st.frame)
  let st2 := st1.set xhi (ahi.eval st1)
  let st3 := st2.set qlo 0#32
  let st4 := st3.set qhi 0#32
  let st5 := st4.set rlo 0#32
  let st6 := st5.set rhi 0#32
  let st7 := st6.set cnt 0#32
  have hinit : Reaches ctx (seqs [.mov xlo alo, .mov xhi ahi, .mov qlo (.imm 0), .mov qhi (.imm 0),
      .mov rlo (.imm 0), .mov rhi (.imm 0), .mov cnt (.imm 0)]) st { st with frame := st7 } :=
    Reaches.of_execPure (by simp only [execPure, seqs, Option.bind_some]; rfl)
  -- Loop invariant at iteration i ≤ 64
  let inv : Nat → Flat.State 32 → Prop := fun i s =>
    s.frame.dataAddr = st.frame.dataAddr ∧ s.mem = st.mem ∧ s.world = st.world ∧
    s.cost = st.cost + i ∧
    (∀ k < alloc.nextSlot, k ≠ qlo → k ≠ qhi → k ≠ rlo → k ≠ rhi →
      s.frame.slots k = st.frame.slots k) ∧
    s.frame.slots cnt = BitVec.ofNat 32 i ∧
    s.frame.slots xlo = BitVec.ofNat 32 (((x * 2 ^ i) % 2 ^ 64) % 2 ^ 32) ∧
    s.frame.slots xhi = BitVec.ofNat 32 (((x * 2 ^ i) % 2 ^ 64) / 2 ^ 32) ∧
    s.frame.slots qlo = BitVec.ofNat 32 (((x / 2 ^ (64 - i)) / y) % 2 ^ 32) ∧
    s.frame.slots qhi = BitVec.ofNat 32 (((x / 2 ^ (64 - i)) / y) / 2 ^ 32) ∧
    s.frame.slots rlo = BitVec.ofNat 32 (((x / 2 ^ (64 - i)) % y) % 2 ^ 32) ∧
    s.frame.slots rhi = BitVec.ofNat 32 (((x / 2 ^ (64 - i)) % y) / 2 ^ 32)
  have hinv0 : inv 0 { st with frame := st7 } := by
    have hahi_ne : ∀ m ∈ operandSlots ahi, m ≠ xlo := fun m hm => by have := ahiBelow m hm; omega
    refine ⟨rfl, rfl, rfl, rfl, fun k hk h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [st7, st6, st5, st4, st3, st2, st1, Frame.set_slots, h1, h2, h3, h4,
        show k ≠ xlo by omega, show k ≠ xhi by omega, show k ≠ cnt by omega]
    · simp [st7, Frame.set_slots]
    · simp [st7, st6, st5, st4, st3, st2, st1, Frame.set_slots, halo, Nat.mod_eq_of_lt hx,
        show xlo ≠ cnt by omega, show xlo ≠ rhi by omega, show xlo ≠ rlo by omega,
        show xlo ≠ qhi by omega, show xlo ≠ qlo by omega, show xlo ≠ xhi by omega]
    · simp [st7, st6, st5, st4, st3, st2, st1, Frame.set_slots, eval_set_ne _ _ _ hahi_ne, hahi,
        Nat.mod_eq_of_lt hx, show xhi ≠ cnt by omega, show xhi ≠ rhi by omega,
        show xhi ≠ rlo by omega, show xhi ≠ qhi by omega, show xhi ≠ qlo by omega]
    · simp [st7, st6, st5, st4, st3, Frame.set_slots, qr1, qr2, qNe,
        show qlo ≠ cnt by omega, Nat.div_eq_of_lt hx]
    · simp [st7, st6, st5, st4, st3, Frame.set_slots, qr3, qr4,
        show qhi ≠ cnt by omega, Nat.div_eq_of_lt hx]
    · simp [st7, st6, st5, st4, st3, Frame.set_slots, rNe,
        show rlo ≠ cnt by omega, Nat.div_eq_of_lt hx]
    · simp [st7, st6, st5, st4, st3, Frame.set_slots,
        show rhi ≠ cnt by omega, Nat.div_eq_of_lt hx]
  let subStep := seqs
    [.bin brw .ult (.slot rlo) blo, .bin rlo .sub (.slot rlo) blo,
      .bin rhi .sub (.slot rhi) bhi, .bin rhi .sub (.slot rhi) (.slot brw),
      .bin qlo .bor (.slot qlo) (.imm 1)]
  let loopBody := seqs
    [.bin test .ult (.slot cnt) (.imm 64), .ite (.slot test) .skip (.br 1), .tick 1,
      .bin topX .shr (.slot xhi) (.imm 31),
      .bin rhi .shl (.slot rhi) (.imm 1), .bin t1 .shr (.slot rlo) (.imm 31),
      .bin rhi .bor (.slot rhi) (.slot t1),
      .bin rlo .shl (.slot rlo) (.imm 1), .bin rlo .bor (.slot rlo) (.slot topX),
      .bin t1 .shr (.slot xlo) (.imm 31),
      .bin xhi .shl (.slot xhi) (.imm 1), .bin xhi .bor (.slot xhi) (.slot t1),
      .bin xlo .shl (.slot xlo) (.imm 1),
      .bin t1 .shr (.slot qlo) (.imm 31),
      .bin qhi .shl (.slot qhi) (.imm 1), .bin qhi .bor (.slot qhi) (.slot t1),
      .bin qlo .shl (.slot qlo) (.imm 1),
      .bin ge .ult bhi (.slot rhi), .bin eqHi .eq bhi (.slot rhi),
      .bin leLo .ule blo (.slot rlo), .bin t2 .band (.slot eqHi) (.slot leLo),
      .bin ge .bor (.slot ge) (.slot t2),
      .ite (.slot ge) subStep .skip,
      .bin cnt .add (.slot cnt) (.imm 1), .br 0]
  obtain ⟨out, ends, st', rfl, ok⟩ := Ends.loop (ctx := ctx) (body := loopBody) inv
    (fun out => ∃ st', out = .branch 1 st' ∧ inv 64 st') 64
    (fun i s hi holds => by
      rcases holds with ⟨hda, hmem, hworld, hcost, hpres, hcnt, hxlo, hxhi, hqlo, hqhi, hrlo, hrhi⟩
      have htest := Reaches.bin (ctx := ctx) s test .ult (.slot cnt) (.imm 64)
      let s0 := { s with frame := s.frame.set test (Flat.BinOp.ult.eval (s.frame.slots cnt) 64#32) }
      by_cases hilt : i < 64
      · left
        refine ⟨hilt, ?_⟩
        have htest1 : s0.frame.slots test = 1#32 := by
          simp [s0, Frame.set_slots, hcnt, Flat.BinOp.eval, BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), hilt]
        have hite_skip : Reaches ctx (.ite (.slot test) .skip (.br 1)) s0 s0 :=
          Reaches.ite_true (by simp [Flat.Operand.eval, htest1]) (Reaches.skip (ctx := ctx) (st := s0))
        have htick := Reaches.tick (ctx := ctx) s0 1
        let s_tk := { s0 with cost := s0.cost + 1 }
        have hmath := udiv64_step_math hilt hx hy0 hy
        dsimp only at hmath
        rcases hmath with ⟨hrlt, hqlt, hr'lt, hr_next, hq_next, hx_next⟩
        -- Preservation of slots in `s_tk`
        have hs_tk_pres : ∀ k < alloc.nextSlot, k ≠ qlo → k ≠ qhi → k ≠ rlo → k ≠ rhi →
            s_tk.frame.slots k = st.frame.slots k := fun k hk h1 h2 h3 h4 => by
          simpa [s_tk, s0, Frame.set_slots, show k ≠ test by omega] using hpres k hk h1 h2 h3 h4
        have hblo_tk : blo.eval s_tk.frame = BitVec.ofNat 32 (y % 2 ^ 32) := by
          rw [hblo_ne blo s_tk bloBelow ⟨qloNot.2.2.1, qhiNot.2.2.1, rloNot.2.2.1, rhiNot.2.2.1⟩ hs_tk_pres, hblo]
        have hbhi_tk : bhi.eval s_tk.frame = BitVec.ofNat 32 (y / 2 ^ 32) := by
          rw [hblo_ne bhi s_tk bhiBelow ⟨qloNot.2.2.2, qhiNot.2.2.2, rloNot.2.2.2, rhiNot.2.2.2⟩ hs_tk_pres, hbhi]
        -- Step 1: topX
        have b_topX := Reaches.bin (ctx := ctx) s_tk topX .shr (.slot xhi) (.imm 31)
        let s_topX := { s_tk with frame := s_tk.frame.set topX (Flat.BinOp.shr.eval (s_tk.frame.slots xhi) 31#32) }
        have htopX_val : s_topX.frame.slots topX = BitVec.ofNat 32 (((x * 2 ^ i) % 2 ^ 64) / 2 ^ 63) := by
          simp only [s_topX, s_tk, s0, Frame.set_slots, ↓reduceIte, show xhi ≠ test by omega, hxhi,
            Flat.BinOp.eval]
          apply BitVec.eq_of_toNat_eq
          have hxm : (x * 2 ^ i) % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 :=
            Nat.div_lt_of_lt_mul (h64 ▸ Nat.mod_lt _ (by decide))
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxm,
            show (31 : Nat) % 2 ^ 32 = 31 by decide, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_div_eq_div_mul, show 2 ^ 32 * 2 ^ 31 = 2 ^ 63 by decide,
            Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [show 2 ^ 63 * 2 ^ 32 = 2 ^ 95 by decide]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)))]
        -- Remaining 18 bins before `ite`, stepped via `execPure` in 3 chunks
        let f_rhi1 := s_topX.frame.set rhi (Flat.BinOp.shl.eval (s_topX.frame.slots rhi) 1#32)
        let f_t1_1 := f_rhi1.set t1 (Flat.BinOp.shr.eval (f_rhi1.slots rlo) 31#32)
        let f_rhi2 := f_t1_1.set rhi (Flat.BinOp.bor.eval (f_t1_1.slots rhi) (f_t1_1.slots t1))
        let f_rlo1 := f_rhi2.set rlo (Flat.BinOp.shl.eval (f_rhi2.slots rlo) 1#32)
        let f_rlo2 := f_rlo1.set rlo (Flat.BinOp.bor.eval (f_rlo1.slots rlo) (f_rlo1.slots topX))
        let f_t1_2 := f_rlo2.set t1 (Flat.BinOp.shr.eval (f_rlo2.slots xlo) 31#32)
        let f_xhi1 := f_t1_2.set xhi (Flat.BinOp.shl.eval (f_t1_2.slots xhi) 1#32)
        let f_xhi2 := f_xhi1.set xhi (Flat.BinOp.bor.eval (f_xhi1.slots xhi) (f_xhi1.slots t1))
        let f_xlo1 := f_xhi2.set xlo (Flat.BinOp.shl.eval (f_xhi2.slots xlo) 1#32)
        let f_t1_3 := f_xlo1.set t1 (Flat.BinOp.shr.eval (f_xlo1.slots qlo) 31#32)
        let f_qhi1 := f_t1_3.set qhi (Flat.BinOp.shl.eval (f_t1_3.slots qhi) 1#32)
        let f_qhi2 := f_qhi1.set qhi (Flat.BinOp.bor.eval (f_qhi1.slots qhi) (f_qhi1.slots t1))
        let f_qlo1 := f_qhi2.set qlo (Flat.BinOp.shl.eval (f_qhi2.slots qlo) 1#32)
        let f_ge1 := f_qlo1.set ge (Flat.BinOp.ult.eval (bhi.eval f_qlo1) (f_qlo1.slots rhi))
        let f_eqHi := f_ge1.set eqHi (Flat.BinOp.eq.eval (bhi.eval f_ge1) (f_ge1.slots rhi))
        let f_leLo := f_eqHi.set leLo (Flat.BinOp.ule.eval (blo.eval f_eqHi) (f_eqHi.slots rlo))
        let f_t2 := f_leLo.set t2 (Flat.BinOp.band.eval (f_leLo.slots eqHi) (f_leLo.slots leLo))
        let f_ge2 := f_t2.set ge (Flat.BinOp.bor.eval (f_t2.slots ge) (f_t2.slots t2))
        let s_rlo2 : Flat.State 32 := { s_topX with frame := f_rlo2 }
        let s_qlo1 : Flat.State 32 := { s_topX with frame := f_qlo1 }
        let s_ge1 : Flat.State 32 := { s_topX with frame := f_ge1 }
        let s_eqHi : Flat.State 32 := { s_topX with frame := f_eqHi }
        let s_ge2 : Flat.State 32 := { s_topX with frame := f_ge2 }
        let c_a := seqs [.bin rhi .shl (.slot rhi) (.imm 1),
            .bin t1 .shr (.slot rlo) (.imm 31), .bin rhi .bor (.slot rhi) (.slot t1),
            .bin rlo .shl (.slot rlo) (.imm 1), .bin rlo .bor (.slot rlo) (.slot topX)]
        let c_b := seqs [.bin t1 .shr (.slot xlo) (.imm 31),
            .bin xhi .shl (.slot xhi) (.imm 1), .bin xhi .bor (.slot xhi) (.slot t1),
            .bin xlo .shl (.slot xlo) (.imm 1), .bin t1 .shr (.slot qlo) (.imm 31),
            .bin qhi .shl (.slot qhi) (.imm 1), .bin qhi .bor (.slot qhi) (.slot t1),
            .bin qlo .shl (.slot qlo) (.imm 1)]
        let c_c := seqs [.bin ge .ult bhi (.slot rhi), .bin eqHi .eq bhi (.slot rhi),
            .bin leLo .ule blo (.slot rlo), .bin t2 .band (.slot eqHi) (.slot leLo),
            .bin ge .bor (.slot ge) (.slot t2)]
        have hex_a : execPure s_topX.frame c_a = some f_rlo2 := by simp only [c_a, execPure, seqs, Option.bind_some]; rfl
        have hex_b : execPure f_rlo2 c_b = some f_qlo1 := by simp only [c_b, execPure, seqs, Option.bind_some]; rfl
        have hex_c : execPure f_qlo1 c_c = some f_ge2 := by simp only [c_c, execPure, seqs, Option.bind_some]; rfl
        have hr_a : Reaches ctx c_a s_topX s_rlo2 := Reaches.of_execPure hex_a
        have hr_b : Reaches ctx c_b s_rlo2 s_qlo1 := Reaches.of_execPure hex_b
        have hr_c : Reaches ctx c_c s_qlo1 s_ge2 := Reaches.of_execPure hex_c
        have hr_bins : Reaches ctx (seqs [.bin rhi .shl (.slot rhi) (.imm 1),
            .bin t1 .shr (.slot rlo) (.imm 31), .bin rhi .bor (.slot rhi) (.slot t1),
            .bin rlo .shl (.slot rlo) (.imm 1), .bin rlo .bor (.slot rlo) (.slot topX),
            .bin t1 .shr (.slot xlo) (.imm 31), .bin xhi .shl (.slot xhi) (.imm 1),
            .bin xhi .bor (.slot xhi) (.slot t1), .bin xlo .shl (.slot xlo) (.imm 1),
            .bin t1 .shr (.slot qlo) (.imm 31), .bin qhi .shl (.slot qhi) (.imm 1),
            .bin qhi .bor (.slot qhi) (.slot t1), .bin qlo .shl (.slot qlo) (.imm 1),
            .bin ge .ult bhi (.slot rhi), .bin eqHi .eq bhi (.slot rhi),
            .bin leLo .ule blo (.slot rlo), .bin t2 .band (.slot eqHi) (.slot leLo),
            .bin ge .bor (.slot ge) (.slot t2)]) s_topX s_ge2 :=
          Reaches.seqs_append hr_a (Reaches.seqs_append hr_b hr_c)
        -- Compute values at s_ge2
        let r' := 2 * ((x / 2 ^ (64 - i)) % y) + ((x * 2 ^ i) % 2 ^ 64) / 2 ^ 63
        let q' := 2 * ((x / 2 ^ (64 - i)) / y)
        have htop_lt : ((x * 2 ^ i) % 2 ^ 64) / 2 ^ 63 < 2 :=
          Nat.div_lt_of_lt_mul (by rw [show 2 ^ 63 * 2 = 2 ^ 64 by decide]; exact Nat.mod_lt _ (Nat.pow_pos (by omega)))
        have hrlo_topX : s_topX.frame.slots rlo = BitVec.ofNat 32 (((x / 2 ^ (64 - i)) % y) % 2 ^ 32) := by
          simpa [s_topX, s_tk, s0, Frame.set_slots, show rlo ≠ topX by omega, show rlo ≠ test by omega] using hrlo
        have hrhi_topX : s_topX.frame.slots rhi = BitVec.ofNat 32 (((x / 2 ^ (64 - i)) % y) / 2 ^ 32) := by
          simpa [s_topX, s_tk, s0, Frame.set_slots, show rhi ≠ topX by omega, show rhi ≠ test by omega] using hrhi
        have hrlo_rlo2 : f_rlo2.slots rlo = BitVec.ofNat 32 (r' % 2 ^ 32) := by
          simp only [f_rlo2, f_rlo1, f_rhi2, f_t1_1, f_rhi1, Frame.set_slots, ↓reduceIte, rNe, rNe.symm,
            show rlo ≠ t1 by omega, show topX ≠ rhi by omega, show topX ≠ t1 by omega, show topX ≠ rlo by omega,
            htopX_val, hrlo_topX]
          exact shl1_lo (a := (x / 2 ^ (64 - i)) % y) htop_lt
        have hrhi_rlo2 : f_rlo2.slots rhi = BitVec.ofNat 32 (r' / 2 ^ 32) := by
          simp only [f_rlo2, f_rlo1, f_rhi2, f_t1_1, f_rhi1, Frame.set_slots, ↓reduceIte, rNe, rNe.symm,
            show rhi ≠ t1 by omega, show rlo ≠ t1 by omega, show rlo ≠ rhi by omega, hrlo_topX, hrhi_topX]
          exact shl1_hi (a := (x / 2 ^ (64 - i)) % y) hrlt htop_lt
        have hrlo_q1 : f_qlo1.slots rlo = BitVec.ofNat 32 (r' % 2 ^ 32) :=
          (execPure_slots hex_b (by simp [c_b, pureWrites, seqs, qr1.symm, qr2.symm, qr3.symm, qr4.symm,
            show rlo ≠ t1 by omega, show rlo ≠ xlo by omega, show rlo ≠ xhi by omega])).trans hrlo_rlo2
        have hrhi_q1 : s_qlo1.frame.slots rhi = BitVec.ofNat 32 (r' / 2 ^ 32) :=
          (execPure_slots hex_b (by simp [c_b, pureWrites, seqs, qr1.symm, qr2.symm, qr3.symm, qr4.symm,
            show rhi ≠ t1 by omega, show rhi ≠ xlo by omega, show rhi ≠ xhi by omega])).trans hrhi_rlo2
        have hrlo_ge2 : s_ge2.frame.slots rlo = BitVec.ofNat 32 (r' % 2 ^ 32) :=
          (execPure_slots hex_c (by simp [c_c, pureWrites, seqs, show rlo ≠ ge by omega, show rlo ≠ t2 by omega,
            show rlo ≠ leLo by omega, show rlo ≠ eqHi by omega])).trans hrlo_q1
        have hrhi_ge2 : s_ge2.frame.slots rhi = BitVec.ofNat 32 (r' / 2 ^ 32) :=
          (execPure_slots hex_c (by simp [c_c, pureWrites, seqs, show rhi ≠ ge by omega, show rhi ≠ t2 by omega,
            show rhi ≠ leLo by omega, show rhi ≠ eqHi by omega])).trans hrhi_q1
        have hxlo_ge2 : s_ge2.frame.slots xlo = BitVec.ofNat 32 (((x * 2 ^ (i + 1)) % 2 ^ 64) % 2 ^ 32) := by
          rw [execPure_slots hex_c (by simp [c_c, pureWrites, seqs, show xlo ≠ ge by omega, show xlo ≠ t2 by omega,
            show xlo ≠ leLo by omega, show xlo ≠ eqHi by omega])]
          simp only [f_qlo1, f_qhi2, f_qhi1, f_t1_3, f_xlo1, f_xhi2, f_xhi1, f_t1_2, Frame.set_slots, ↓reduceIte,
            show xlo ≠ qlo by omega, show xlo ≠ qhi by omega, show xlo ≠ t1 by omega, show xlo ≠ xhi by omega]
          rw [execPure_slots hex_a (by simp [c_a, pureWrites, seqs, show xlo ≠ rlo by omega, show xlo ≠ rhi by omega, show xlo ≠ t1 by omega])]
          simp only [s_topX, s_tk, s0, Frame.set_slots, show xlo ≠ topX by omega, show xlo ≠ test by omega, hxlo]
          rw [← hx_next, show (((x * 2 ^ i) % 2 ^ 64 * 2) % 2 ^ 64) % 2 ^ 32 = (2 * ((x * 2 ^ i) % 2 ^ 64)) % 2 ^ 32 by omega]
          exact shl1_only ((x * 2 ^ i) % 2 ^ 64)
        have hxhi_ge2 : s_ge2.frame.slots xhi = BitVec.ofNat 32 (((x * 2 ^ (i + 1)) % 2 ^ 64) / 2 ^ 32) := by
          rw [execPure_slots hex_c (by simp [c_c, pureWrites, seqs, show xhi ≠ ge by omega, show xhi ≠ t2 by omega,
            show xhi ≠ leLo by omega, show xhi ≠ eqHi by omega])]
          simp only [f_qlo1, f_qhi2, f_qhi1, f_t1_3, f_xlo1, f_xhi2, f_xhi1, f_t1_2, Frame.set_slots, ↓reduceIte,
            show xhi ≠ qlo by omega, show xhi ≠ qhi by omega, show xhi ≠ t1 by omega, show xhi ≠ xlo by omega,
            show t1 ≠ xhi by omega, show xlo ≠ t1 by omega]
          rw [execPure_slots hex_a (by simp [c_a, pureWrites, seqs, show xhi ≠ rlo by omega, show xhi ≠ rhi by omega, show xhi ≠ t1 by omega]),
            execPure_slots hex_a (by simp [c_a, pureWrites, seqs, show xlo ≠ rlo by omega, show xlo ≠ rhi by omega, show xlo ≠ t1 by omega])]
          simp only [s_topX, s_tk, s0, Frame.set_slots, ↓reduceIte, show xhi ≠ topX by omega, show xhi ≠ test by omega,
            show xlo ≠ topX by omega, show xlo ≠ test by omega, hxlo, hxhi, Flat.BinOp.eval]
          apply BitVec.eq_of_toNat_eq
          have hm1 : (x * 2 ^ i) % 2 ^ 64 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
          have hm2 : (x * 2 ^ i) % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 :=
            Nat.div_lt_of_lt_mul (h64 ▸ Nat.mod_lt _ (by decide))
          simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2,
            show (1 : Nat) % 2 ^ 32 = 1 by decide, show (31 : Nat) % 2 ^ 32 = 31 by decide,
            Nat.shiftLeft_eq, Nat.pow_one, Nat.shiftRight_eq_div_pow]
          rw [← hx_next]
          have hlo1 : ((x * 2 ^ i) % 2 ^ 64 / 2 ^ 32) * 2 % 2 ^ 32 =
              2 * (((x * 2 ^ i) % 2 ^ 64 / 2 ^ 32) % 2 ^ 31) := by omega
          rw [hlo1]
          by_cases hb0 : (x * 2 ^ i) % 2 ^ 64 % 2 ^ 32 / 2 ^ 31 = 0
          · rw [hb0]; simp; omega
          · have hb1 : (x * 2 ^ i) % 2 ^ 64 % 2 ^ 32 / 2 ^ 31 = 1 := by omega
            rw [hb1, two_mul_or_one]; omega
        have hqlo_ge2 : s_ge2.frame.slots qlo = BitVec.ofNat 32 (q' % 2 ^ 32) := by
          rw [execPure_slots hex_c (by simp [c_c, pureWrites, seqs, show qlo ≠ ge by omega, show qlo ≠ t2 by omega,
            show qlo ≠ leLo by omega, show qlo ≠ eqHi by omega])]
          simp only [f_qlo1, f_qhi2, f_qhi1, f_t1_3, f_xlo1, f_xhi2, f_xhi1, f_t1_2, Frame.set_slots, ↓reduceIte,
            qNe, show qlo ≠ t1 by omega, show qlo ≠ xlo by omega, show qlo ≠ xhi by omega]
          rw [execPure_slots hex_a (by simp [c_a, pureWrites, seqs, qr1, qr2, qr3, qr4, show qlo ≠ t1 by omega])]
          simp only [s_topX, s_tk, s0, Frame.set_slots, ↓reduceIte, show qlo ≠ topX by omega, show qlo ≠ test by omega, hqlo]
          exact shl1_only ((x / 2 ^ (64 - i)) / y)
        have hqhi_ge2 : s_ge2.frame.slots qhi = BitVec.ofNat 32 (q' / 2 ^ 32) := by
          rw [execPure_slots hex_c (by simp [c_c, pureWrites, seqs, show qhi ≠ ge by omega, show qhi ≠ t2 by omega,
            show qhi ≠ leLo by omega, show qhi ≠ eqHi by omega])]
          simp only [f_qlo1, f_qhi2, f_qhi1, f_t1_3, f_xlo1, f_xhi2, f_xhi1, f_t1_2, Frame.set_slots, ↓reduceIte,
            qNe, qNe.symm, show qhi ≠ t1 by omega, show qhi ≠ xlo by omega, show qhi ≠ xhi by omega,
            show t1 ≠ qhi by omega, show qlo ≠ xlo by omega, show qlo ≠ xhi by omega, show qlo ≠ t1 by omega]
          rw [execPure_slots hex_a (by simp [c_a, pureWrites, seqs, qr1, qr2, qr3, qr4, show qhi ≠ t1 by omega]),
            execPure_slots hex_a (by simp [c_a, pureWrites, seqs, qr1, qr2, qr3, qr4, show qlo ≠ t1 by omega])]
          simp only [s_topX, s_tk, s0, Frame.set_slots, ↓reduceIte, show qhi ≠ topX by omega, show qhi ≠ test by omega,
            show qlo ≠ topX by omega, show qlo ≠ test by omega, hqlo, hqhi]
          simpa [q'] using shl1_hi (a := (x / 2 ^ (64 - i)) / y) (b := 0) hqlt (by omega)
        -- Preservation at s_qlo1 and s_ge2
        have hs_qlo1_pres : ∀ k < alloc.nextSlot, k ≠ qlo → k ≠ qhi → k ≠ rlo → k ≠ rhi →
            s_qlo1.frame.slots k = st.frame.slots k := fun k hk h1 h2 h3 h4 => by
          rw [execPure_slots hex_b (by simp [c_b, pureWrites, seqs, h1, h2, show k ≠ t1 by omega,
              show k ≠ xlo by omega, show k ≠ xhi by omega]),
            execPure_slots hex_a (by simp [c_a, pureWrites, seqs, h3, h4, show k ≠ t1 by omega])]
          simpa [s_topX, Frame.set_slots, show k ≠ topX by omega] using hs_tk_pres k hk h1 h2 h3 h4
        have hs_ge2_pres : ∀ k < alloc.nextSlot, k ≠ qlo → k ≠ qhi → k ≠ rlo → k ≠ rhi →
            s_ge2.frame.slots k = st.frame.slots k := fun k hk h1 h2 h3 h4 =>
          (execPure_slots hex_c (by simp [c_c, pureWrites, seqs, show k ≠ ge by omega, show k ≠ t2 by omega,
            show k ≠ leLo by omega, show k ≠ eqHi by omega])).trans (hs_qlo1_pres k hk h1 h2 h3 h4)
        have hge_val : s_ge2.frame.slots ge = BitVec.ofNat 32 (if y ≤ r' then 1 else 0) := by
          have hbhi_q1 : bhi.eval s_qlo1.frame = BitVec.ofNat 32 (y / 2 ^ 32) := by
            rw [hblo_ne bhi s_qlo1 bhiBelow ⟨qloNot.2.2.2, qhiNot.2.2.2, rloNot.2.2.2, rhiNot.2.2.2⟩ hs_qlo1_pres, hbhi]
          have hbhi_ge1 : bhi.eval s_ge1.frame = BitVec.ofNat 32 (y / 2 ^ 32) := by
            rw [hblo_ne bhi s_ge1 bhiBelow ⟨qloNot.2.2.2, qhiNot.2.2.2, rloNot.2.2.2, rhiNot.2.2.2⟩
              (fun k hk h1 h2 h3 h4 => by simpa [s_ge1, f_ge1, Frame.set_slots, show k ≠ ge by omega] using hs_qlo1_pres k hk h1 h2 h3 h4), hbhi]
          have hblo_eq : blo.eval s_eqHi.frame = BitVec.ofNat 32 (y % 2 ^ 32) := by
            rw [hblo_ne blo s_eqHi bloBelow ⟨qloNot.2.2.1, qhiNot.2.2.1, rloNot.2.2.1, rhiNot.2.2.1⟩
              (fun k hk h1 h2 h3 h4 => by simpa [s_eqHi, f_eqHi, f_ge1, Frame.set_slots, show k ≠ eqHi by omega, show k ≠ ge by omega] using hs_qlo1_pres k hk h1 h2 h3 h4), hblo]
          have hrhi_ge1 : s_ge1.frame.slots rhi = BitVec.ofNat 32 (r' / 2 ^ 32) := by
            simpa [s_ge1, f_ge1, Frame.set_slots, show rhi ≠ ge by omega] using hrhi_q1
          have hrlo_eq : s_eqHi.frame.slots rlo = BitVec.ofNat 32 (r' % 2 ^ 32) := by
            simpa [s_eqHi, f_eqHi, f_ge1, Frame.set_slots, show rlo ≠ eqHi by omega, show rlo ≠ ge by omega] using hrlo_q1
          dsimp only [s_ge2, f_ge2, f_t2, f_leLo]
          simp only [Frame.set_slots, ↓reduceIte, show ge ≠ t2 by omega, show ge ≠ leLo by omega,
            show eqHi ≠ leLo by omega]
          rw [hblo_eq, hrlo_eq]
          dsimp only [s_eqHi, f_eqHi]
          simp only [Frame.set_slots, ↓reduceIte, show ge ≠ eqHi by omega]
          rw [hbhi_ge1, hrhi_ge1]
          dsimp only [s_ge1, f_ge1]
          simp only [Frame.set_slots, ↓reduceIte]
          rw [hbhi_q1, hrhi_q1]
          exact udiv64_ge_eval hy hr'lt
        -- Now handle `.ite (.slot ge) subStep .skip`
        have hite_branch : ∃ s_after, Reaches ctx (.ite (.slot ge) subStep .skip) s_ge2 s_after ∧
            s_after.frame.dataAddr = st.frame.dataAddr ∧ s_after.mem = st.mem ∧
            s_after.world = st.world ∧ s_after.cost = st.cost + (i + 1) ∧
            (∀ k < alloc.nextSlot, k ≠ qlo → k ≠ qhi → k ≠ rlo → k ≠ rhi →
              s_after.frame.slots k = st.frame.slots k) ∧
            s_after.frame.slots xlo = BitVec.ofNat 32 (((x * 2 ^ (i + 1)) % 2 ^ 64) % 2 ^ 32) ∧
            s_after.frame.slots xhi = BitVec.ofNat 32 (((x * 2 ^ (i + 1)) % 2 ^ 64) / 2 ^ 32) ∧
            s_after.frame.slots qlo = BitVec.ofNat 32 (((x / 2 ^ (64 - (i + 1))) / y) % 2 ^ 32) ∧
            s_after.frame.slots qhi = BitVec.ofNat 32 (((x / 2 ^ (64 - (i + 1))) / y) / 2 ^ 32) ∧
            s_after.frame.slots rlo = BitVec.ofNat 32 (((x / 2 ^ (64 - (i + 1))) % y) % 2 ^ 32) ∧
            s_after.frame.slots rhi = BitVec.ofNat 32 (((x / 2 ^ (64 - (i + 1))) % y) / 2 ^ 32) ∧
            s_after.frame.slots cnt = BitVec.ofNat 32 i := by
          have hcnt_ge2 : s_ge2.frame.slots cnt = BitVec.ofNat 32 i := by
            rw [execPure_slots hex_c (by simp [c_c, pureWrites, seqs, show cnt ≠ ge by omega, show cnt ≠ t2 by omega,
                show cnt ≠ leLo by omega, show cnt ≠ eqHi by omega]),
              execPure_slots hex_b (by simp [c_b, pureWrites, seqs, show cnt ≠ qlo by omega, show cnt ≠ qhi by omega,
                show cnt ≠ t1 by omega, show cnt ≠ xlo by omega, show cnt ≠ xhi by omega]),
              execPure_slots hex_a (by simp [c_a, pureWrites, seqs, show cnt ≠ rlo by omega, show cnt ≠ rhi by omega, show cnt ≠ t1 by omega])]
            simpa [s_topX, s_tk, s0, Frame.set_slots, show cnt ≠ topX by omega, show cnt ≠ test by omega] using hcnt
          by_cases hle : y ≤ r'
          · have hge1 : s_ge2.frame.slots ge = 1#32 := by simp [hge_val, hle]
            let f_brw := s_ge2.frame.set brw (Flat.BinOp.ult.eval (s_ge2.frame.slots rlo) (blo.eval s_ge2.frame))
            let f_rlo := f_brw.set rlo (Flat.BinOp.sub.eval (f_brw.slots rlo) (blo.eval f_brw))
            let f_rhi1' := f_rlo.set rhi (Flat.BinOp.sub.eval (f_rlo.slots rhi) (bhi.eval f_rlo))
            let f_rhi2' := f_rhi1'.set rhi (Flat.BinOp.sub.eval (f_rhi1'.slots rhi) (f_rhi1'.slots brw))
            let f_qlo' := f_rhi2'.set qlo (Flat.BinOp.bor.eval (f_rhi2'.slots qlo) 1#32)
            let s_brw : Flat.State 32 := { s_ge2 with frame := f_brw }
            let s_rlo : Flat.State 32 := { s_ge2 with frame := f_rlo }
            let s_rhi1' : Flat.State 32 := { s_ge2 with frame := f_rhi1' }
            let s_rhi2' : Flat.State 32 := { s_ge2 with frame := f_rhi2' }
            let s_qlo' : Flat.State 32 := { s_ge2 with frame := f_qlo' }
            have hex_sub : execPure s_ge2.frame subStep = some f_qlo' := by
              simp only [subStep, execPure, seqs, Option.bind_some]; rfl
            have hsub_reach : Reaches ctx subStep s_ge2 s_qlo' := Reaches.of_execPure hex_sub
            have hblo_ge2 : blo.eval s_ge2.frame = BitVec.ofNat 32 (y % 2 ^ 32) := by
              rw [hblo_ne blo s_ge2 bloBelow ⟨qloNot.2.2.1, qhiNot.2.2.1, rloNot.2.2.1, rhiNot.2.2.1⟩ hs_ge2_pres, hblo]
            have hblo_brw : blo.eval s_brw.frame = BitVec.ofNat 32 (y % 2 ^ 32) := by
              rw [hblo_ne blo s_brw bloBelow ⟨qloNot.2.2.1, qhiNot.2.2.1, rloNot.2.2.1, rhiNot.2.2.1⟩, hblo]
              intro k hk h1 h2 h3 h4; simpa [s_brw, f_brw, Frame.set_slots, show k ≠ brw by omega] using hs_ge2_pres k hk h1 h2 h3 h4
            have hbhi_rlo : bhi.eval s_rlo.frame = BitVec.ofNat 32 (y / 2 ^ 32) := by
              rw [hblo_ne bhi s_rlo bhiBelow ⟨qloNot.2.2.2, qhiNot.2.2.2, rloNot.2.2.2, rhiNot.2.2.2⟩, hbhi]
              intro k hk h1 h2 h3 h4; simpa [s_rlo, f_rlo, f_brw, Frame.set_slots, h3, show k ≠ brw by omega] using hs_ge2_pres k hk h1 h2 h3 h4
            refine ⟨s_qlo', Reaches.ite_true (by simp [Flat.Operand.eval, hge1]) hsub_reach,
              hda, hmem, hworld, by simp [s_qlo', s_ge2, s_topX, s_tk, s0, hcost]; omega,
              fun k hk h1 h2 h3 h4 => (execPure_slots hex_sub (by simp [subStep, pureWrites, seqs, h1, h3, h4, show k ≠ brw by omega])).trans (hs_ge2_pres k hk h1 h2 h3 h4),
              (execPure_slots hex_sub (by simp [subStep, pureWrites, seqs]; omega)).trans hxlo_ge2,
              (execPure_slots hex_sub (by simp [subStep, pureWrites, seqs]; omega)).trans hxhi_ge2,
              ?_, ?_, ?_, ?_,
              (execPure_slots hex_sub (by simp [subStep, pureWrites, seqs]; omega)).trans hcnt_ge2⟩
            · -- qlo
              simp only [s_qlo', f_qlo', f_rhi2', f_rhi1', f_rlo, f_brw, Frame.set_slots, ↓reduceIte,
                show qlo ≠ rhi by omega, show qlo ≠ rlo by omega, show qlo ≠ brw by omega,
                hqlo_ge2, Flat.BinOp.eval]
              rw [← hq_next, if_pos hle]
              apply BitVec.eq_of_toNat_eq
              dsimp only [q']
              have hqm : (2 * ((x / 2 ^ (64 - i)) / y)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
              simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqm,
                show (1 : Nat) % 2 ^ 32 = 1 by decide]
              rw [two_mul_mod_or_one, Nat.mod_mod]
            · -- qhi
              simp only [s_qlo', f_qlo', f_rhi2', f_rhi1', f_rlo, f_brw, Frame.set_slots, ↓reduceIte,
                show qhi ≠ qlo by omega, show qhi ≠ rhi by omega, show qhi ≠ rlo by omega,
                show qhi ≠ brw by omega, hqhi_ge2]
              rw [← hq_next, if_pos hle]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_ofNat]
              dsimp only [q']
              have hq_div : (2 * (x / 2 ^ (64 - i) / y) + 1) / 2 ^ 32 = (2 * (x / 2 ^ (64 - i) / y)) / 2 ^ 32 := by omega
              rw [hq_div]
            · -- rlo
              dsimp only [s_qlo', f_qlo', f_rhi2', f_rhi1', f_rlo]
              simp only [Frame.set_slots, ↓reduceIte, show rlo ≠ qlo by omega,
                show rlo ≠ rhi by omega]
              rw [show blo.eval f_brw = BitVec.ofNat 32 (y % 2 ^ 32) from hblo_brw]
              dsimp only [f_brw]
              simp only [Frame.set_slots, ↓reduceIte, show rlo ≠ brw by omega,
                hrlo_ge2, Flat.BinOp.eval]
              rw [← hr_next, ite_eq_left hle]
              exact udiv64_sub_lo hle
            · -- rhi
              dsimp only [s_qlo', f_qlo', f_rhi2', f_rhi1']
              simp only [Frame.set_slots, ↓reduceIte, show rhi ≠ qlo by omega]
              rw [hbhi_rlo]
              dsimp only [s_rlo, f_rlo]
              simp only [Frame.set_slots, ↓reduceIte, show rhi ≠ rlo by omega]
              dsimp only [s_brw, f_brw]
              simp only [Frame.set_slots, ↓reduceIte, show rhi ≠ brw by omega,
                show brw ≠ rhi by omega, show brw ≠ rlo by omega, hrhi_ge2, hrlo_ge2]
              rw [hblo_ge2]
              simp only [Flat.BinOp.eval]
              rw [← hr_next, if_pos hle]
              exact udiv64_sub_hi hy hr'lt hle
          · have hge0 : s_ge2.frame.slots ge = 0#32 := by simp [hge_val, hle]
            refine ⟨s_ge2, Reaches.ite_false (by simp [Flat.Operand.eval, hge0]) (Reaches.skip (ctx := ctx) (st := s_ge2)),
              hda, hmem, hworld, by simp [s_ge2, s_topX, s_tk, s0, hcost]; omega,
              hs_ge2_pres, hxlo_ge2, hxhi_ge2,
              by rw [← hq_next, if_neg hle]; exact hqlo_ge2,
              by rw [← hq_next, if_neg hle]; exact hqhi_ge2,
              by rw [← hr_next, if_neg hle]; exact hrlo_ge2,
              by rw [← hr_next, if_neg hle]; exact hrhi_ge2,
              hcnt_ge2⟩
        obtain ⟨s_after, hite_reach, ha_da, ha_mem, ha_world, ha_cost, ha_pres, ha_xlo, ha_xhi,
          ha_qlo, ha_qhi, ha_rlo, ha_rhi, ha_cnt⟩ := hite_branch
        have b_cnt := Reaches.bin (ctx := ctx) s_after cnt .add (.slot cnt) (.imm 1)
        let s_next := { s_after with frame := s_after.frame.set cnt (Flat.BinOp.add.eval (s_after.frame.slots cnt) 1#32) }
        have hbody_reach : Ends ctx loopBody s (.branch 0 s_next) :=
          Ends.seqs_cons htest (Ends.seqs_cons hite_skip (Ends.seqs_cons htick
            (Ends.seqs_cons b_topX (Ends.seqs_append hr_bins
              (Ends.seqs_cons hite_reach (Ends.seqs_cons b_cnt (by simpa [seqs] using Ends.br s_next 0)))
              (by simp)))))
        refine ⟨s_next, hbody_reach, ha_da, ha_mem, ha_world, ha_cost, fun k hk h1 h2 h3 h4 => ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [s_next, Frame.set_slots, show k ≠ cnt by omega] using ha_pres k hk h1 h2 h3 h4
        · simp only [s_next, Frame.set_slots, ↓reduceIte, ha_cnt, Flat.BinOp.eval]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 32)]
        · simpa [s_next, Frame.set_slots, show xlo ≠ cnt by omega] using ha_xlo
        · simpa [s_next, Frame.set_slots, show xhi ≠ cnt by omega] using ha_xhi
        · simpa [s_next, Frame.set_slots, show qlo ≠ cnt by omega] using ha_qlo
        · simpa [s_next, Frame.set_slots, show qhi ≠ cnt by omega] using ha_qhi
        · simpa [s_next, Frame.set_slots, show rlo ≠ cnt by omega] using ha_rlo
        · simpa [s_next, Frame.set_slots, show rhi ≠ cnt by omega] using ha_rhi
      · right
        have hi64 : i = 64 := by omega
        subst hi64
        have htest0 : s0.frame.slots test = 0#32 := by
          dsimp only [s0]; rw [Frame.set_slots]; simp only [↓reduceIte, Flat.Operand.eval, hcnt]; decide
        refine ⟨.branch 1 s0, ?_, ?_, s0, rfl, ?_⟩
        · exact Ends.seqs_cons htest (Ends.seqs_stop (Ends.ite_false (by change Flat.Operand.eval s0.frame (.slot test) = 0#32; rw [Flat.Operand.eval, htest0]) (Ends.br s0 1)) (fun _ eq => by cases eq))
        · intro _ eq; cases eq
        · refine ⟨hda, hmem, hworld, hcost, fun k hk h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [s0, Frame.set_slots, show k ≠ test by omega] using hpres k hk h1 h2 h3 h4
          all_goals simp [s0, Frame.set_slots, show cnt ≠ test by omega,
            show xlo ≠ test by omega, show xhi ≠ test by omega, show qlo ≠ test by omega,
            show qhi ≠ test by omega, show rlo ≠ test by omega, show rhi ≠ test by omega, *])
    0 { st with frame := st7 } (by omega) hinv0
  have hreach_loop : Reaches ctx (.block (.loop loopBody)) { st with frame := st7 } st' := (Ends.block ends).2
  have hreach : Reaches ctx (seqs [.mov xlo alo, .mov xhi ahi, .mov qlo (.imm 0), .mov qhi (.imm 0),
      .mov rlo (.imm 0), .mov rhi (.imm 0), .mov cnt (.imm 0), .block (.loop loopBody)]) st st' :=
    Reaches.seqs_append hinit hreach_loop
  rcases ok with ⟨hda, hmem, hworld, hcost, hpres, -, -, -, hqlo, hqhi, hrlo, hrhi⟩
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hqlo hqhi hrlo hrhi
  have hcode' : seqs [.mov xlo alo, .mov xhi ahi, .mov qlo (.imm 0), .mov qhi (.imm 0),
      .mov rlo (.imm 0), .mov rhi (.imm 0), .mov cnt (.imm 0), .block (.loop loopBody)] = code := by
    rw [← hcode]
  rw [hcode'] at hreach
  exact ⟨st', hafter_next, hafter_work, hreach, hpres, hda, hmem, hworld, hcost, hqlo, hqhi, hrlo, hrhi⟩

end Millipede.Lower.Sim
