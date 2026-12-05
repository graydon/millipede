module

public import Millipede.Target.X64.Lent.Step
public import Millipede.Link.CallSym

@[expose] public section

/-!
# Loads and stores of a lent block

A load or store whose address lies in a lent block is simulated by the same code as one in a live
block. A load reads Lin's bytes, which the lent block holds readable though maybe not writable, so
it needs a load law over readable memory (`Ops.LdRead`, which x64 meets by `selOps_ldRead`).
A store writes bytes that the caller lends writable, and those bytes lie apart from the stack
region, so the old relation of the state without lent blocks survives the store and the lent blocks
hold Lin's bytes after it.

Theorem map: `LentOk.access` places an access in a lent block below `2 ^ 47`, readable
(`ReadOk`) and outside the stack region, using `inRange_iff` and `ofNat_shift`. `sim_loadLent` runs
the address code, the readable load and `fin`, takes the relation of the state without lent blocks
from `Laws.sim_fin`, and keeps the lent blocks by `lentOk_keep`, because `Laws.run_finOut` shows
the same code stores nothing outside the region. `sim_storeLent` runs the address code and the
store, moves the relation to the new bytes by `matchAt_heap` (with `blockOk_keep` and `inRegion`),
then to the new registers by `matchAt_keep`, and relates the lent blocks by `LentOk.store`.
-/

namespace Millipede.Sel

open Flat (Heap Operand)

/-! ## Addresses in a lent block -/

/-- An address is in the `n` bytes from `b`, when they do not wrap, exactly when it lies between
`b` and `b + n` as a number. -/
theorem inRange_iff {b y : UInt64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) :
    Memory.InRange b n y ↔ b.toNat ≤ y.toNat ∧ y.toNat < b.toNat + n := by
  simp only [Memory.InRange, UInt64.toNat_sub]
  have := y.toNat_lt; have := b.toNat_lt
  by_cases hyb : b.toNat ≤ y.toNat
  · rw [show 2 ^ 64 - b.toNat + y.toNat = 2 ^ 64 + (y.toNat - b.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Byte `i` of an access from `ad` inside a block from `B` is byte `ad - B + i` of the block. -/
theorem ofNat_shift {B ad : UInt64} {i : Nat} (hB : B.toNat ≤ ad.toNat) (h : ad.toNat + i < 2 ^ 64) :
    ad + UInt64.ofNat i = B + UInt64.ofNat (ad.toNat - B.toNat + i) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := ad.toNat - B.toNat + i) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The `n` bytes at `base` are readable and equal to Lin's heap at the same addresses. This is
proof-only evidence; it is `BlockOk` without write permission. -/
def ReadOk (m : Memory) (h : Heap) (base : UInt64) (n : Nat) : Prop :=
  ∀ t, t < n → m.readable (base + UInt64.ofNat t) = true ∧
    m.bytes (base + UInt64.ofNat t) = h (base + UInt64.ofNat t)

/-- An access of `n` bytes at `ad` inside a lent block ends below `2 ^ 47`, its bytes are readable
and hold Lin's, and every byte of it lies outside the stack region of `N` words from `lo`. -/
theorem LentOk.access {lo N : Nat} {wr : List (UInt64 × Nat)} {s : Lin.State} {m : Memory}
    (h : LentOk lo N wr s m) (hN : lo + 8 * N ≤ 2 ^ 47) {blk : Block} (hb : blk ∈ s.blocks.lent)
    {ad : UInt64} {n : Nat} (hin : Lin.inDataN blk.base blk.size ad n = true) :
    ad.toNat + n ≤ 2 ^ 47 ∧ ReadOk m s.mem ad n ∧
      ∀ y, Memory.InRange ad n y → ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y := by
  have hin' := of_decide_eq_true hin
  have hc := h.canon blk hb
  have hap := h.apart blk hb
  refine ⟨by omega, fun i hi => ?_, fun y hy hR => ?_⟩
  · rw [ofNat_shift hin'.1 (by omega)]
    exact h.bytes blk hb _ (by omega)
  · rw [inRange_iff (by omega)] at hy
    rw [inRange_iff (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hR
    omega

/-- An address between `lo` and the end of the stack region of `N` words is in the region. -/
theorem inRegion {lo N : Nat} (hN : lo + 8 * N ≤ 2 ^ 47) {y : UInt64} (h1 : lo ≤ y.toNat)
    (h2 : y.toNat < lo + 8 * N) : Memory.InRange (UInt64.ofNat lo) (8 * N) y := by
  rw [inRange_iff (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-- The lent blocks stay related across a store of `n` bytes at `ad` that keeps them and every
permission, when the machine and Lin then hold the same bytes in the stored range and their old
bytes outside it and outside the stack region. -/
theorem LentOk.store {lo N : Nat} {wr : List (UInt64 × Nat)} {s s' : Lin.State} {m m' : Memory}
    (h : LentOk lo N wr s m) (hN : lo + 8 * N ≤ 2 ^ 47) (hl : s'.blocks.lent = s.blocks.lent)
    (hF : Memory.Frame m m')
    {ad : UInt64} {n : Nat} (hin : ∀ y, Memory.InRange ad n y → m'.bytes y = s'.mem y)
    (hout : ∀ y, ¬ Memory.InRange ad n y → ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
      m'.bytes y = m.bytes y ∧ s'.mem y = s.mem y) :
    LentOk lo N wr s' m' where
  bytes blk hb t ht := by
    rw [hl] at hb
    obtain ⟨hr, he⟩ := h.bytes blk hb t ht
    refine ⟨by simp only [Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact hr, ?_⟩
    by_cases hy : Memory.InRange ad n (blk.base + UInt64.ofNat t)
    · exact hin _ hy
    · have hR := lent_outside hN (h.apart blk hb) (h.canon blk hb) ht
      rw [(hout _ hy hR).1, (hout _ hy hR).2]; exact he
  apart blk hb := h.apart blk (hl ▸ hb)
  canon blk hb := h.canon blk (hl ▸ hb)
  writable r hr t ht := by
    have := h.writable r hr t ht
    simp only [Memory.writable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact this

/-- A related block stays related in a memory and heap that keep every permission and the
block's bytes. -/
theorem blockOk_keep {m m' : Memory} {h h' : Heap} {B : UInt64} {n : Nat} (hB : BlockOk m h B n)
    (hF : Memory.Frame m m')
    (hk : ∀ t, t < n → m'.bytes (B + UInt64.ofNat t) = m.bytes (B + UInt64.ofNat t) ∧
      h' (B + UInt64.ofNat t) = h (B + UInt64.ofNat t)) : BlockOk m' h' B n := fun t ht => by
  obtain ⟨hr, hw, he⟩ := hB t ht
  refine ⟨?_, ?_, by rw [(hk t ht).1, (hk t ht).2]; exact he⟩ <;>
    simp only [Memory.readable, Memory.writable, Memory.permAt, Memory.page, hF.1, hF.2.1] <;>
    assumption

/-! ## Loads and stores of a lent block -/

/-- The access of a load or store, which lies in a lent block of Lin state `s`; a store's bytes
are also writable in the machine memory `mem`. Every other instruction has none. -/
def lentAccess (s : Lin.State) (mem : Memory) : Lin.Instr → Prop
  | .load w _ a off => ∃ blk ∈ s.blocks.lent,
      Lin.inDataN blk.base blk.size (a.eval s.frame + off) w.bytes = true
  | .store w a off _ => (∃ blk ∈ s.blocks.lent,
      Lin.inDataN blk.base blk.size (a.eval s.frame + off) w.bytes = true) ∧
      ∀ t, t < w.bytes → mem.writable (a.eval s.frame + off + UInt64.ofNat t) = true
  | _ => False

section Statements
variable {A : Asm.Arch} (abi : Abi A.isa) (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A)
  (symTab : String → Option UInt64) (lo N : Nat) (cnt : Lin.Fn → Lin.Instr → Nat)

/-- `LocalOk` for an access in a lent block: a step in the running activation whose access lies in
a lent block, writable when it stores, takes `cnt fn ins` machine steps, at least one, that keep
the stack pointer, to a state that `MatchL` relates to the next Lin state with the same frame word,
and outside the stack region the machine holds Lin's bytes after the step when it did before.
When `own` is set, every state of the run before its end is at an own call site. -/
def LocalOkL (pred : Lin.Instr → Prop) (own : Bool := false) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (wr : List (UInt64 × Nat)) (ins : Lin.Instr),
    MatchL C P AP symTab lo N wr s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    lentAccess s m.mem ins →
    0 < cnt fn ins ∧ ∃ m', (M abi).run oracle (m, c) (cnt fn ins) = some (m', c + cnt fn ins) ∧
      MatchL C P AP symTab lo N wr ((Lin.exec costModel oracle P fn ins s).getD s) m' fn f a j ∧
      (MemOut lo N s m.mem → MemOut lo N ((Lin.exec costModel oracle P fn ins s).getD s) m'.mem) ∧
      AndOwn own (RunAll abi oracle (fun x => A.isa.sp x.regs = A.isa.sp m.regs) (m, c) (cnt fn ins))
        (OwnBefore abi P AP symTab oracle m c (cnt fn ins))

end Statements

variable {A : Asm.Arch}

/-- The law of an ISA's load from memory that is readable but maybe not writable: run with `ea`
at `ad`, `ldW` puts Lin's value at `ad` into the destination of `x` and changes no memory and no
other location register. -/
def Ops.LdRead (O : Ops A) (abi : Abi A.isa) (C : Conv A) : Prop :=
  ∀ {oracle : Oracle} (w : Flat.Width) (x : Nat) (o : Operand) (off : UInt64)
    {t : MState A.isa.Regs} {h : Heap} {ad : UInt64},
    ReadOk t.mem h ad w.bytes → ad.toNat + w.bytes ≤ 2 ^ 47 → O.ea t.regs o off = ad →
    t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (O.ldW w (O.dst (C.k + C.c) x) o off) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      O.get t'.regs (O.dst (C.k + C.c) x) = h.load w ad ∧
      O.KeepsBut (C.k + C.c) t.regs t'.regs (O.dst (C.k + C.c) x)

namespace Ops

variable {O : Ops A} {abi : Abi A.isa} {C : Conv A} {D : Selector A}
  {cnt : Lin.Prog → Lin.Fn → Lin.Instr → Nat} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat} {own : Bool}

/-- Run from a state with the stack region and a related state's `sp`, `st x r` runs
straight-line code that keeps every byte outside the stack region. -/
theorem Laws.run_stOut (hO : O.Laws abi C D cnt) {oracle : Oracle} {s : Lin.State}
    {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {x : Nat} {r : O.Reg}
    (hx : x < fn.frame) (hr : O.stOk r) {t : MState A.isa.Regs} (hR : Region t.mem lo N)
    (hsp : A.isa.sp t.regs = A.isa.sp m.regs) (hh : t.world.halted = false) (hOk : O.Ok t) :
    ∃ t', runIs abi oracle (O.st x r) t = some t' ∧ (∀ i ∈ O.st x r, StraightC C abi oracle i) ∧
      ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → t'.mem.bytes y = t.mem.bytes y := by
  by_cases hxk : x < C.k + C.c
  · obtain ⟨t2, h2, hm2, -, -, -, -⟩ := hO.run_stReg (oracle := oracle) (t := t) hxk hr hh hOk
    exact ⟨t2, h2, hO.straight_st oracle x r hr, fun y _ => by rw [hm2]⟩
  have hroom := hM.room
  have := C.slot_word fn x hx (by omega)
  have := C.off_data fn
  have htop := hM.region.top
  -- the slot store writes eight bytes of the stack region
  obtain ⟨mem', hwr, -, -, -, -⟩ :=
    writeWord_wa hR (show j + x - C.slotB < N by omega) (O.get t.regs r)
  obtain ⟨t2, h2, hm2, -, -, -⟩ :=
    hO.run_st (oracle := oracle) hM hok hr (by omega) hx hsp hh hOk hwr
  refine ⟨t2, h2, hO.straight_st oracle x r hr, fun y hy => ?_⟩
  rw [hm2]
  refine Memory.write_outside _ _ _ _ _ hwr fun hin => hy (inRegion htop ?_ ?_) <;>
  · rw [natBytes_length, inRange_iff (by rw [wa_toNat (by omega)]; omega), wa_toNat (by omega)] at hin
    omega

/-- Run from a state with the stack region and a related state's `sp`, `fin x r` runs
straight-line code that keeps every byte outside the stack region. -/
theorem Laws.run_finOut (hO : O.Laws abi C D cnt) {oracle : Oracle} {s : Lin.State}
    {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {x : Nat} {r : O.Reg}
    (hx : x < fn.frame) (hr : (C.k + C.c) ≤ x → O.stOk r) {t : MState A.isa.Regs}
    (hR : Region t.mem lo N) (hsp : A.isa.sp t.regs = A.isa.sp m.regs) (hh : t.world.halted = false)
    (hOk : O.Ok t) :
    ∃ t', runIs abi oracle (O.fin (C.k + C.c) x r) t = some t' ∧
      (∀ i ∈ O.fin (C.k + C.c) x r, StraightC C abi oracle i) ∧
      ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → t'.mem.bytes y = t.mem.bytes y := by
  by_cases hxk : x < C.k + C.c
  · rw [show O.fin (C.k + C.c) x r = [] by simp [fin, hxk]]
    exact ⟨t, rfl, by simp, fun _ _ => rfl⟩
  rw [show O.fin (C.k + C.c) x r = O.st x r by simp [fin, hxk]]
  exact hO.run_stOut hM hok hx (hr (by omega)) hR hsp hh hOk

/-- Outside the stack region the machine holds Lin's bytes after a store when it did before, if
the machine and Lin then hold the same bytes in the stored range and their old bytes outside it. -/
theorem MemOut.store {lo N : Nat} {s s' : Lin.State} {m m' : Memory} (h : MemOut lo N s m)
    {ad : UInt64} {n : Nat} (hin : ∀ y, Memory.InRange ad n y → m'.bytes y = s'.mem y)
    (hout : ∀ y, ¬ Memory.InRange ad n y → ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
      m'.bytes y = m.bytes y ∧ s'.mem y = s.mem y) :
    MemOut lo N s' m' := fun y hy => by
  by_cases hi : Memory.InRange ad n y
  · exact hin y hi
  · rw [(hout y hi hy).1, (hout y hi hy).2]; exact h y hy

/-- The case `load w x o off` of an address in a lent block, whose code is the address code `memX`,
`ldW w (dst x)` and `fin x`. The load reads Lin's bytes, which the lent block holds readable, and
the code stores nothing outside the stack region, so the lent blocks stay related. -/
theorem sim_loadLent (hO : O.Laws abi C D cnt) (hX : O.MemLaws abi C D cnt) (hR : O.LdRead abi C)
    {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) (hsel : select D P = .ok AP)
    (hwf : P.Wf) :
    LocalOkL abi C P AP symTab lo N (cnt P) (fun i => ∃ w x a off, i = .load w x a off) own := by
  intro oracle costModel s m c fn f a j wr ins hML hi ⟨w, x, o, off, he⟩ hacc
  subst he
  have hM := hML.base
  have htop := hM.region.top
  obtain ⟨hok, hblk, ⟨is, code, hr, hen, hc⟩, hx, ho⟩ :=
    case_start hl hsel hwf hM hi (hX.sel_load P · s.pc fn w x o off)
  -- the access lies in a lent block, whose bytes the machine holds readable as Lin's
  obtain ⟨blk, hb, hin⟩ := hacc
  obtain ⟨h47, hRd, -⟩ := hML.lent.access htop hb hin
  obtain ⟨pre, t, rfl, hlen, hpre, h1, hm1, hw1, hsp1, hOk1, hv1, hK1⟩ :=
    hX.run_memX (oracle := oracle) hM hok ho hr hen
  obtain ⟨t₂, h2, hm2, hw2, hsp2, hOk2, hv2, hk2⟩ := hR (oracle := oracle) w x o off
    (hm1 ▸ hRd) h47 hv1 (hw1 ▸ hM.halted) hOk1
  rw [loadIs, ← List.append_assoc] at hr hen
  rw [hX.cnt_load, ← hlen]
  refine ⟨by have := hX.ldW_pos w (O.dst (C.k + C.c) x) o off; simp [loadIs]; omega, ?_⟩
  have hdx : x < (C.k + C.c) → O.dst (C.k + C.c) x = O.preg x := fun h => by simp [dst, h]
  have hdr : (C.k + C.c) ≤ x → O.stOk (O.dst (C.k + C.c) x) := fun h => by
    have hd : O.dst (C.k + C.c) x = O.r0 := (by simp [dst]; omega); rw [hd]; exact hO.st0
  have hpre' := List.forall_mem_append.2 ⟨hpre, hX.straight_ldW oracle w _ o off (hO.ldOk_dst x)⟩
  have hrun2 : runIs abi oracle (pre ++ O.ldW w (O.dst (C.k + C.c) x) o off) m = some t₂ := by
    rw [runIs_append, h1, Option.bind_some, h2]
  -- the old simulation relates the state without lent blocks
  obtain ⟨m', r1, r2, r3, r4⟩ :=
    hO.sim_fin (s' := strip ((Lin.exec costModel oracle P fn (.load w x o off) s).getD s))
    hl hil hM hok hblk (pc_lt hi) hx hdr hdx hr ⟨_, _, hr, hen, hc⟩ hpre' hrun2 (hm2.trans hm1)
    (fun z hz hzx => by
      rw [hk2 z hz fun h => ?_]; exact hK1 z hz
      unfold dst at h; split at h
      · exact hzx (hO.preg_inj z x hz ‹_› h)
      · exact hO.ne_r0 z hz h)
    (hsp2.trans hsp1) hOk2 (hw2.trans (hw1.trans hM.world)) hM.run rfl rfl rfl rfl
    (by rw [hv2]; rfl) rfl (hO.saves_of hM hi (by simp [RegAlloc.Live.defs]) hx (by simp)) c
  -- the same code, run directly, keeps every byte outside the stack region
  obtain ⟨t₃, h3, hs3, hout3⟩ := hO.run_finOut (oracle := oracle) hM hok hx hdr
    ((hm2.trans hm1) ▸ hM.region) (hsp2.trans hsp1) (hw2 ▸ hw1 ▸ hM.halted) hOk2
  have hs := List.forall_mem_append.2 ⟨hpre', hs3⟩
  have hrun : runIs abi oracle (pre ++ O.ldW w (O.dst (C.k + C.c) x) o off ++
      O.fin (C.k + C.c) x (O.dst (C.k + C.c) x)) m = some t₃ := by
    rw [runIs_append, hrun2, Option.bind_some, h3]
  obtain ⟨hrun', hF, -⟩ :=
    run_straight (abi := abi) hil c hM.wx hen (by rw [hM.rip]; exact hc) (fun i h => (hs i h).1) hrun
  obtain rfl : m' = t₃ := by
    exact congrArg Prod.fst (Option.some.inj (r1.symm.trans hrun'))
  simp only [loadIs, List.length_append, Nat.add_assoc] at r1 r3 r4 ⊢
  exact ⟨m', r1, ⟨r2, lentOk_keep htop hML.lent rfl hF fun y hy => ⟨by rw [hout3 y hy, hm2, hm1], rfl⟩⟩,
    fun hMO y hy => by rw [hout3 y hy, hm2, hm1]; exact hMO y hy, .mk r3 fun _ => r4⟩

/-- The case `store w o off o'` of an address in a lent block whose bytes are writable, whose code
is the address code `memX`, `src r1 o'` and `stW w`. Only the stored bytes change, and they lie
outside the stack region, so the old relation holds of the state without lent blocks and the lent
blocks hold Lin's bytes after the store. -/
theorem sim_storeLent (hO : O.Laws abi C D cnt) (hX : O.MemLaws abi C D cnt)
    {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) (hsel : select D P = .ok AP)
    (hwf : P.Wf) :
    LocalOkL abi C P AP symTab lo N (cnt P) (fun i => ∃ w a off b, i = .store w a off b) own := by
  intro oracle costModel s m c fn f a j wr ins hML hi ⟨w, o, off, o', he⟩ hacc
  subst he
  obtain ⟨⟨blk, hb, hin⟩, hwrt⟩ := hacc
  have hM := hML.base
  have htop := hM.region.top
  obtain ⟨hok, hblk, ⟨is, code, hr, hen, hc⟩, ho⟩ :=
    case_start hl hsel hwf hM hi (hX.sel_store P · s.pc fn w o off o')
  -- the stored bytes lie in a lent block, outside the stack region, and are writable
  obtain ⟨h47, hRd, hout⟩ := hML.lent.access htop hb hin
  have hBO : BlockOk m.mem s.mem (o.eval s.frame + off) w.bytes :=
    fun t ht => ⟨(hRd t ht).1, hwrt t ht, (hRd t ht).2⟩
  obtain ⟨pre, t, rfl, hlen, hpre, h1, hm1, hw1, hsp1, hOk1, hv1, hK1⟩ :=
    hX.run_memX (oracle := oracle) hM hok (fun y hy => ho y (by simp at hy ⊢; exact Or.inl hy)) hr hen
  obtain ⟨t₃, h3, hR', -, hout3, hw3, hsp3, hk3⟩ := hX.run_storeIs hO (oracle := oracle)
    (Dm := o.eval s.frame + off) (ad := 0) hM hok w o off
    (fun y hy => ho y (by simp at hy ⊢; exact Or.inr hy)) hm1 hsp1 (hw1 ▸ hM.halted) hOk1 hK1
    (hm1 ▸ hBO) h47 (by simp) (by rw [hv1, UInt64.add_zero]; rfl)
  simp only [UInt64.add_zero] at hR' hout3
  rw [hX.cnt_store, ← hlen]
  refine ⟨by have := hX.storeIs_pos w o off o'; omega, ?_⟩
  have hK : O.Keeps (C.k + C.c) m.regs t₃.regs := hK1.trans hk3
  have hs := List.forall_mem_append.2 ⟨hpre, hX.straight_storeIs hO oracle w o off o'⟩
  have hrun : runIs abi oracle (pre ++ O.storeIs w o off o') m = some t₃ := by
    rw [runIs_append, h1, Option.bind_some, h3]
  obtain ⟨hrun', hF, hwx, hpc', hall⟩ :=
    run_straight (abi := abi) hil c hM.wx hen (by rw [hM.rip]; exact hc) (fun i h => (hs i h).1) hrun
  have hown := run_straight_pcIn (abi := abi) hil c hM.wx hen (by rw [hM.rip]; exact hc)
    (fun i h => (hs i h).1) hrun
  rw [hM.rip, (Asm.resolveAt_size hl _ _ _ _ hr hen).1] at hown
  simp only [List.length_append] at hrun' hall hown
  -- the store keeps the bytes of the stack region, in the machine and in Lin's heap
  have hin3 : ∀ y, Memory.InRange (o.eval s.frame + off) w.bytes y →
      t₃.mem.bytes y = s.mem.store w (o.eval s.frame + off) (o'.eval s.frame) y :=
    fun y hy => blockOk_inRange (ad := 0) (n := w.bytes) hR' (by simp) (by rwa [UInt64.add_zero])
  have hkeep : ∀ y, ¬ Memory.InRange (o.eval s.frame + off) w.bytes y →
      t₃.mem.bytes y = m.mem.bytes y ∧
        s.mem.store w (o.eval s.frame + off) (o'.eval s.frame) y = s.mem y :=
    fun y hy => ⟨by rw [hout3 y hy, hm1], store_outside _ _ _ _ _ hy⟩
  have hreg : ∀ y : UInt64, lo ≤ y.toNat → y.toNat < lo + 8 * N →
      t₃.mem.bytes y = m.mem.bytes y ∧
        s.mem.store w (o.eval s.frame + off) (o'.eval s.frame) y = s.mem y :=
    fun y h1 h2 => hkeep y fun hy => hout y hy (inRegion htop h1 h2)
  -- first the new bytes with the old registers, then the new registers
  have hM1 : MatchAt C P AP symTab lo N
      { strip s with mem := s.mem.store w (o.eval s.frame + off) (o'.eval s.frame) }
      { m with mem := t₃.mem } fn f a j :=
    Comp.X64.matchAt_heap hM rfl rfl rfl rfl rfl rfl rfl rfl rfl hwx hF
      (fun B hB => blockOk_keep (framesB_live hM.frames B hB) hF fun t ht => by
        have hpl := framesB_blocks (by omega) hM.frames B hB
        have hBt : (B.base + UInt64.ofNat t).toNat = B.base.toNat + t := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := t) (by omega),
            Nat.mod_eq_of_lt (by omega)]
        exact hreg _ (by omega) (by omega))
      fun y h1 h2 _ => (hreg y (by omega) h2).1
  refine ⟨_, hrun', ⟨matchAt_keep hM1 rfl rfl rfl rfl rfl rfl rfl (hw3.trans hw1)
    (hall _ (Nat.le_refl _) _ hrun') (by show s.pc + 1 ≤ _; have := pc_lt hi; omega) ?_
    (fun z hz => by rw [hO.reg_get _ _ hz, hO.reg_get _ _ hz]; exact hK z hz)
    (runIs_regOk hs hrun hM.regOk) (runIs_ra (s := m) hs hrun),
    hML.lent.store htop rfl hF hin3 fun y hy _ => hkeep y hy⟩,
    fun hMO => MemOut.store hMO hin3 fun y hy _ => hkeep y hy, .mk hall fun _ => ownBefore_of_block hM hblk hown⟩
  rw [hpc', hM.rip, (Asm.resolveAt_size hl _ _ _ _ hr hen).1]
  show _ = a + UInt64.ofNat (f.labelOff ((strip s).pc + 1))
  rw [labelOff_succ f hblk, UInt64.ofNat_add, UInt64.add_assoc]

end Ops

end Millipede.Sel

namespace Millipede.Memory

/-- `m` with write permission at every address, each address a page of its own. -/
def widen (m : Memory) : Memory where
  pageBits := 0
  bytes := m.bytes
  perm p := ⟨(m.permAt (UInt64.ofNat p)).r, true, (m.permAt (UInt64.ofNat p)).x⟩

/-- A memory narrows the memory with write permission everywhere. -/
theorem narrow_widen (m : Memory) : Narrow m m.widen where
  bytes := rfl
  readable a := by simp [readable, widen, permAt, page]
  executable a := by simp [executable, widen, permAt, page]
  writable _ _ := rfl

end Millipede.Memory

namespace Millipede.X64

variable {mb : Sel.Flags} {pl : Plat} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}

set_option allowUnsafeReducibility true in
attribute [local reducible] isa

open Sel

/-- x64's load reads memory that is readable but maybe not writable, because a load is the same
load in the memory with write permission everywhere. -/
theorem selOps_ldRead {k c : Nat} : (selOps k c mb pl).LdRead linux (conv k c mb pl bt lf) := by
  intro oracle w x o off t h ad hR h47 hv hh _
  have hd : dreg k c x ≠ .rsp := by unfold dreg; split <;> simp
  have hn := Memory.narrow_widen t.mem
  have hB : BlockOk t.mem.widen h ad w.bytes :=
    fun i hi => ⟨by rw [← hn.readable]; exact (hR i hi).1, rfl, (hR i hi).2⟩
  have hl : loadW t.mem (ad + 0) w = some (h.load w (ad + 0)) := by
    have := load_data hB (by omega) w 0 (by simp)
    cases w <;> simpa only [loadW, load8_narrow hn, load64_narrow hn] using this
  rw [UInt64.add_zero] at hl
  have hv' : (if disp off then t.regs.gpr (ixR k c o) + off else t.regs.gpr .rax) = ad := hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts hd (h.load w ad) (encode (ldWR w (dreg k c x) (memM k c o off))).length (t := t)
  exact ⟨_, runIs_one hh (exec_ldWR _ (by rw [memM_addr, hv']; exact hl)), h1, h2, h3, trivial, h4,
    fun z _ hz => h5 _ hz⟩

end Millipede.X64
