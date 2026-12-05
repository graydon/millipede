module

public import Millipede.Target.X64.Lent.Mem

@[expose] public section

/-!
# System calls with a buffer in a lent block

A `write` may send bytes from a lent block, and a `read` may receive bytes into a lent block that
the caller lends writable. The code is the same as for a buffer in a live block. The buffer lies
outside the stack region, so it is none of the bytes that the system-call code may write besides
its own, when the convention's scratch bytes lie at or above the bottom of the region. The old
simulation then relates the state without lent blocks, and every byte outside the stack region
after the block is the call's, so the lent blocks stay related.

Theorem map: `read_dataR` reads a readable buffer and `MatchAt.not_scr_out` keeps it apart from
the scratch bytes. `sim_writeMemLent` and `sim_readMemLent` take the relation of the state without
lent blocks from `sim_sys` (for `read`, after `matchAt_heap` moves it to the written bytes, which
lie outside the region) and run the final store again by `Laws.sys_tail`, which shows it keeps
every byte outside the region; `lentOk_keep` and `LentOk.store` then relate the lent blocks.
-/

namespace Millipede.Sel

open Flat (Heap Operand)

/-- A read of `n` bytes from `D` that are readable gives Lin's bytes there. -/
theorem read_dataR {D : UInt64} {n : Nat} {m : Memory} {h : Heap} (hR : ReadOk m h D n)
    (hDn : D.toNat + n < 2 ^ 64) : m.read D n = some (hbytes h D n) := by
  have hn := Memory.narrow_widen m
  have hB : BlockOk m.widen h D n :=
    fun i hi => ⟨by rw [← hn.readable]; exact (hR i hi).1, rfl, (hR i hi).2⟩
  have := read_data hB (by omega) n 0 (by simp)
  rwa [UInt64.add_zero, ← hn.read] at this

/-- Byte `i` of the `n` bytes from `p` is in their range. -/
theorem inRange_add {p : UInt64} {i n : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    Memory.InRange p n (p + UInt64.ofNat i) := by
  simp only [Memory.InRange]
  rw [show p + UInt64.ofNat i - p = UInt64.ofNat i by grind, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The buffer of an extern call of Lin state `s` lies in a lent block, and a `read`'s buffer is
also writable in the machine memory `mem`. Every other instruction has no such buffer. -/
def lentBuf (s : Lin.State) (mem : Memory) : Lin.Instr → Prop
  | .ext _ _ _ [.word _, .mem p l] _ => ∃ blk ∈ s.blocks.lent,
      Lin.inDataN blk.base blk.size (p.eval s.frame) (l.eval s.frame).toNat = true
  | .ext _ _ _ [.word _, .outMem p l] _ => (∃ blk ∈ s.blocks.lent,
      Lin.inDataN blk.base blk.size (p.eval s.frame) (l.eval s.frame).toNat = true) ∧
      ∀ t, t < (l.eval s.frame).toNat → mem.writable (p.eval s.frame + UInt64.ofNat t) = true
  | _ => False

section Statements
variable {A : Asm.Arch} (abi : Abi A.isa) (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A)
  (symTab : String → Option UInt64) (lo N : Nat) (cnt : Lin.Fn → Lin.Instr → Nat)

/-- `LocalOkK` for an instruction whose access `acc` touches a lent block: under an oracle that
satisfies `Q`, the machine takes at least one and at most `cnt fn ins` steps to a state related to
a Lin state that agrees, on the live locations, with the next Lin state without its lent blocks,
the lent blocks of the next Lin state are related to the machine's memory, and outside the stack
region the machine holds Lin's bytes after the step when it did before. Every state of the run has
its stack pointer at most `w` bytes below the related state's. When `own` is set, every state of
the run before its end is at an own call site. -/
def LocalOkKL (acc : Lin.State → Memory → Lin.Instr → Prop) (pred : Lin.Instr → Prop) (w : Nat := 0)
    (Q : Oracle → Prop := fun _ => True) (own : Bool := false) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (wr : List (UInt64 × Nat)) (ins : Lin.Instr),
    Q oracle → w ≤ 8 * j →
    MatchL C P AP symTab lo N wr s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    acc s m.mem ins →
    ∃ n, 0 < n ∧ n ≤ cnt fn ins ∧ ∃ m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      (∃ s'', (C.flex P).R (strip ((Lin.exec costModel oracle P fn ins s).getD s)) s'' ∧
        MatchAt C P AP symTab lo N s'' m' fn f a j) ∧
      LentOk lo N wr ((Lin.exec costModel oracle P fn ins s).getD s) m'.mem ∧
      (MemOut lo N s m.mem → MemOut lo N ((Lin.exec costModel oracle P fn ins s).getD s) m'.mem) ∧
      RunAll abi oracle (SpWin w m) (m, c) n ∧
      AndOwn own (Quiet abi P AP symTab oracle m c n) (OwnBefore abi P AP symTab oracle m c n)

end Statements

variable {A : Asm.Arch} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat}

/-- A byte outside the stack region is none that a system call made from a related state may
write besides its own, when the convention's scratch bytes lie at or above the region's bottom. -/
theorem MatchAt.not_scr_out {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hscr : ∀ sp y, C.scr symTab lo sp y → lo ≤ y.toNat) {sp : UInt64} {w : Nat} (hw : w ≤ 8 * j)
    (hsp : sp = A.isa.sp m.regs) {y : UInt64} (hy : ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y) :
    ¬ (C.scr symTab lo sp y ∨ SpBelow w sp y) := fun hs => by
  have h1 := (hM.scrAt hw hsp hs).1
  have hroom := matchAt_room hM
  have htop := hM.region.top
  have hMw : m.world = s.world := hM.world
  have hrun : s.world.halted = false := hM.run
  -- every such byte lies between the region's bottom and the running frame
  have h2 : lo ≤ y.toNat := by
    rcases hs with hs | ⟨-, h2⟩
    · exact hscr _ _ hs
    · have hwa : (wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
      rw [hsp, hM.sp, UInt64.toNat_sub, hwa, show 2 ^ 64 - y.toNat + (lo + 8 * j) =
        2 ^ 64 + (lo + 8 * j - y.toNat) by have := y.toNat_lt; omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h2
      omega
  exact hy (inRegion htop h2 (by omega))

/-- An extern call ran with the result `(v, h', w')` changes Lin's heap to `h'` and keeps the
blocks. -/
theorem exec_ext {costModel : CostModel} {oracle : Oracle} {fn : Lin.Fn} {s : Lin.State}
    {sym : String} {nr : Bool} {x : Nat} {args : List Flat.ExtArg} {v : UInt64} {h' : Heap}
    {w' : World} (hext : Flat.extRun oracle sym nr args s.frame s.mem s.world = (v, h', w')) :
    ((Lin.exec costModel oracle P fn (.ext sym nr x args) s).getD s).mem = h' ∧
      ((Lin.exec costModel oracle P fn (.ext sym nr x args) s).getD s).blocks = s.blocks := by
  simp [Lin.exec, hext]

namespace Ops

variable {O : Ops A} {abi : Abi A.isa} {D : Selector A} {cnt : Lin.Prog → Lin.Fn → Lin.Instr → Nat}
  {own : Bool} {w : Nat} {asm : Asm.Assembler A}

/-- The store of `r` into location `x` that ends an extern call's block runs from the state after
the call, with the stack region and a related state's `sp`, and keeps every byte outside the stack
region. -/
theorem Laws.sys_tail (hO : O.Laws abi C D cnt) (hl : asm.Laws) (hil : A.isa.Laws)
    {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true)
    {x : Nat} (hx : x < fn.frame) {r : O.Reg} (hr : O.stOk r) {b X Y : List A.SInstr}
    (hb : b = (X ++ O.trapSI :: Y) ++ (O.st x r).map O.op)
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) b)
    {E : MState A.isa.Regs → Prop} {t : MState A.isa.Regs} {c n : Nat}
    (hS : SegE abi oracle C symTab w E m c n t)
    (hpc : A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) +
      UInt64.ofNat (Asm.seqSize A (X ++ O.trapSI :: Y)))
    (hR : Region t.mem lo N) (hOk : O.Ok t) (hh : t.world.halted = false) :
    ∃ t', (M abi).run oracle (m, c) (n + (O.st x r).length) =
        some (t', c + (n + (O.st x r).length)) ∧ Memory.Frame t.mem t'.mem ∧
      ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → t'.mem.bytes y = t.mem.bytes y := by
  obtain ⟨t2, h2, hs2, hout⟩ := hO.run_stOut (oracle := oracle) hM hok hx hr hR hS.sp hh hOk
  have hcp : SeqAt t.mem (f.refAddr symTab a) (A.isa.pc t.regs) ((O.st x r).map O.op ++ []) := by
    obtain ⟨-, ⟨ins, code, h1, h2, h3⟩⟩ := seqAt_append hl (hb ▸ hcode)
    rw [List.append_nil, hpc]; exact ⟨ins, code, h1, h2, codeAt_frame hM.wx hS.frame _ _ h3⟩
  obtain ⟨S2, -⟩ := seg_post hl hil hM hS hcp rfl (hO.resolveAt_op _ _) hs2 h2
  exact ⟨t2, (Sem.run_add_of hS.leg.run _).trans (by rw [S2.leg.run, Nat.add_assoc]), S2.frame,
    hout⟩

/-- The case `write(o, p, l)` of a buffer in a lent block. After the arguments, the call reads
Lin's bytes, which the lent block holds readable, and the result is stored into location `x`.
Memory changes only in the stack region, so the lent blocks stay related. -/
theorem sim_writeMemLent (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (hl : asm.Laws)
    (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P)
    (hscr : ∀ sp y, C.scr symTab lo sp y → lo ≤ y.toNat)
    (hown : own = true → O.sysSteps ≤ 1 := by intro h; cases h) :
    LocalOkKL abi C P AP symTab lo N (cnt P) lentBuf
      (fun i => ∃ x o p l, i = .ext "write" false x [.word o, .mem p l]) O.sysWin O.oracleOk own := by
  intro oracle costModel s m c fn f a j wr ins hQ hwin hML hi ⟨x, o, p, l, he⟩ hacc
  subst he
  have hM := hML.base
  have htop := hM.region.top
  have hMw : m.world = s.world := hM.world
  have hrun : s.world.halted = false := hM.run
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  have hlm := hE.len_mem _ _ _ _ _ _ _ _ _ _ (Or.inl hsi)
  obtain ⟨mv, hmv, rfl, rfl⟩ := hE.sel_writeMem _ _ _ _ _ _ _ _ _ _ hsi
  obtain ⟨hx, ho, hml, -⟩ := hC.wf
  -- the buffer lies in a lent block, readable and outside the stack region
  obtain ⟨blk, hb, hin⟩ := hacc
  obtain ⟨h47, hRd, hout⟩ := hML.lent.access htop hb hin
  obtain ⟨t, S1, hpc1, hT, hm1, hw1, hn1, ha0, ha1, ha2, hK1⟩ :=
    hE.mem_pre (w := O.sysWin) hO hl hil (oracle := oracle) hM hC.sel.ok (ho o (by simp))
      (hml p l (by simp)) hmv hC.code c
  change O.get t.regs (O.argR 0) = o.eval s.frame at ha0
  change O.get t.regs (O.argR 1) = p.eval s.frame at ha1
  change O.get t.regs (O.argR 2) = l.eval s.frame at ha2
  have hnot : ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
      ¬ O.SysScr C symTab lo (A.isa.sp t.regs) y := fun y hy => hM.not_scr_out hscr hwin S1.sp hy
  obtain ⟨n2, t2, hn0, hn2, S2, hA⟩ := hE.sys_write hsel hT hQ hwin hn1
    (by rw [ha2]; exact hlm _ (by omega))
    (bs := s.mem.read (p.eval s.frame) (l.eval s.frame).toNat)
    (by rw [ha1, ha2, hm1, read_dataR hRd (by omega)]; rfl)
    (by rw [ha1, ha2]; exact fun i hi => hnot _ (hout _ (inRange_add hi (by omega))))
    (c + (O.memLenAt p 0 + mv.length))
  have hwd := hM.sysMem hwin S1.sp hA.mem
  have hF2 := S1.frame.trans S2.frame
  have S := segSys (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (st := (O.st x O.res).map O.op)
    (b := O.memAt p 0 ++ (mv.map O.op ++ O.trapSI :: (O.st x O.res).map O.op))
    (by simp) S1 S2 (fun ho => by have := hown ho; omega) (seqAt_one_pos hl hil hT.code) hpc1
  have hpc2 : A.isa.pc t2.regs = a + UInt64.ofNat (f.labelOff (strip s).pc) +
      UInt64.ofNat (Asm.seqSize A ((O.memAt p 0 ++ mv.map O.op) ++ O.trapSI :: [])) := by
    rw [hA.pc, hpc1]; simp [Asm.seqSize_append, UInt64.add_assoc]
  have hh2 : t2.world.halted = false := by rw [hA.world, ha0, hw1, hMw]; simp [World.call, hrun]
  have hext : Flat.extRun oracle "write" false [.word o, .mem p l] s.frame s.mem s.world =
      ((s.world.call oracle ⟨"write", [o.eval s.frame],
        [s.mem.read (p.eval s.frame) (l.eval s.frame).toNat], []⟩ false).1, s.mem,
       (s.world.call oracle ⟨"write", [o.eval s.frame],
        [s.mem.read (p.eval s.frame) (l.eval s.frame).toNat], []⟩ false).2) := by
    simp [Flat.extRun, Flat.extOutArg, Flat.extHiArg, Flat.extWords, Flat.extBytes, Flat.extCaps]
  rw [hE.cnt_writeMem _ _ _ _ _ _ _ ⟨_, _, _, _, hsi⟩ hmv, ← Nat.add_assoc, ← Nat.add_assoc]
  -- the old simulation relates the state without lent blocks
  obtain ⟨m', r1, r2, r3, r4⟩ := sim_sys hO hl hil hM hC.sel.ok hC.blk hi hx hclob
    hE.st_res (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (by simp) hC.code S hpc2
    (hK1.trans hA.keeps) hE hext (fun _ _ => rfl)
    (hM.memKeep hF2 (region_frame hM.region hF2) (fun i hji hi => by rw [hwd i hji hi, hm1]))
    hA.ok (by rw [hA.world, ha0, hw1, hMw]) (by simp [World.call, hrun])
    (by rw [hA.res, ha0, hw1, hMw])
  -- the same code, run directly, keeps every byte outside the stack region
  obtain ⟨t3, h3, hF3, hout3⟩ := hO.sys_tail hl hil hM hC.sel.ok hx hE.st_res
    (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (by simp) hC.code S hpc2
    (region_frame hM.region hF2) hA.ok hh2
  obtain rfl : m' = t3 := congrArg Prod.fst (Option.some.inj (r1.symm.trans h3))
  obtain ⟨hexm, hexb⟩ := exec_ext (P := P) (costModel := costModel) (fn := fn) (x := x) hext
  have hkeep : ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m'.mem.bytes y = m.mem.bytes y :=
    fun y hy => by rw [hout3 y hy, hA.mem.2 y (hnot y hy), hm1]
  refine ⟨_, by omega, by omega, m', r1, by rw [exec_strip, Option.getD_map] at r2; exact r2,
    lentOk_keep htop hML.lent (by rw [hexb]) (hF2.trans hF3) fun y hy => ⟨hkeep y hy, by rw [hexm]⟩,
    fun hMO y hy => by rw [hkeep y hy, hexm]; exact hMO y hy, r3, r4⟩

/-- The case `read(o, p, l)` into a buffer in a lent block whose bytes are writable. After the
arguments, the call writes the bytes the oracle supplies, as Lin writes the same bytes, and the
result is stored into location `x`. The buffer lies outside the stack region, so the old relation
holds of the state without lent blocks, and the lent blocks hold Lin's bytes after the call. -/
theorem sim_readMemLent (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (hl : asm.Laws)
    (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P)
    (hscr : ∀ sp y, C.scr symTab lo sp y → lo ≤ y.toNat)
    (hown : own = true → O.sysSteps ≤ 1 := by intro h; cases h) :
    LocalOkKL abi C P AP symTab lo N (cnt P) lentBuf (fun i =>
      ∃ x o p l, i = .ext "read" false x [.word o, .outMem p l]) O.sysWin O.oracleOk own := by
  intro oracle costModel s m c fn f a j wr ins hQ hwin hML hi ⟨x, o, p, l, he⟩ hacc
  subst he
  have hM := hML.base
  have htop := hM.region.top
  have hMw : m.world = s.world := hM.world
  have hrun : s.world.halted = false := hM.run
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  have hlm := hE.len_mem _ _ _ _ _ _ _ _ _ _ (Or.inr hsi)
  obtain ⟨mv, hmv, rfl, rfl⟩ := hE.sel_readMem _ _ _ _ _ _ _ _ _ _ hsi
  obtain ⟨hx, ho, -, hml⟩ := hC.wf
  -- the buffer lies in a lent block, writable and outside the stack region
  obtain ⟨⟨blk, hb, hin⟩, hwrt⟩ := hacc
  obtain ⟨h47, hRd, hout⟩ := hML.lent.access htop hb hin
  have hBO : BlockOk m.mem s.mem (p.eval s.frame) (l.eval s.frame).toNat :=
    fun t ht => ⟨(hRd t ht).1, hwrt t ht, (hRd t ht).2⟩
  obtain ⟨t, S1, hpc1, hT, hm1, hw1, hn1, ha0, ha1, ha2, hK1⟩ :=
    hE.mem_pre (w := O.sysWin) hO hl hil (oracle := oracle) hM hC.sel.ok (ho o (by simp))
      (hml p l (by simp)) hmv hC.code c
  change O.get t.regs (O.argR 0) = o.eval s.frame at ha0
  change O.get t.regs (O.argR 1) = p.eval s.frame at ha1
  change O.get t.regs (O.argR 2) = l.eval s.frame at ha2
  have hnot : ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
      ¬ O.SysScr C symTab lo (A.isa.sp t.regs) y := fun y hy => hM.not_scr_out hscr hwin S1.sp hy
  generalize hq : s.world.ask oracle ⟨"read", [o.eval s.frame], [], [(l.eval s.frame).toNat]⟩ false = q
  generalize hbs : (fitOut [(l.eval s.frame).toNat] q.1.bytesOut).headD [] = bs
  have hbl : bs.length ≤ (l.eval s.frame).toNat := hbs ▸ fitOut_one_le _ _
  obtain ⟨mem', hwr, hR', hF, houtw⟩ := write_data hBO (by omega) bs 0 (by simp; omega)
  simp only [UInt64.add_zero] at hwr hR' houtw
  obtain ⟨n2, t2, hn0, hn2, S2, hA⟩ := hE.sys_read hsel hT hQ hwin (m' := mem') hn1
    (by rw [ha2]; exact hlm _ (by omega))
    (by rw [ha0, ha1, ha2, hm1, hw1, hMw, hq, hbs]; exact hwr)
    (by rw [ha1, ha2]; exact fun i hi => hnot _ (hout _ (inRange_add hi (by omega))))
    (c + (O.memLenAt p 0 + mv.length))
  have hw2 := hA.world
  have hv2 := hA.res
  rw [ha0, ha2, hw1, hMw, hq] at hw2 hv2
  -- Lin's heap after the call: the oracle's bytes in the buffer and the old bytes elsewhere
  have hin3 : ∀ y, Memory.InRange (p.eval s.frame) bs.length y →
      mem'.bytes y = Flat.Heap.writeBytes s.mem (p.eval s.frame) bs y := fun y hy => by
    rw [blockOk_inRange (ad := 0) (n := bs.length) hR' (by simp; omega)
      (by rwa [UInt64.add_zero]), hwrite_eq]
  have hkeep : ∀ y, ¬ Memory.InRange (p.eval s.frame) bs.length y →
      mem'.bytes y = m.mem.bytes y ∧ Flat.Heap.writeBytes s.mem (p.eval s.frame) bs y = s.mem y :=
    fun y hy => ⟨houtw y hy, by
      rw [← hwrite_eq]
      exact hwrite_apart _ _ _ _ fun i hi e => hy (by subst e; exact inRange_add hi (by omega))⟩
  have hreg : ∀ y : UInt64, lo ≤ y.toNat → y.toNat < lo + 8 * N →
      mem'.bytes y = m.mem.bytes y ∧ Flat.Heap.writeBytes s.mem (p.eval s.frame) bs y = s.mem y :=
    fun y h1 h2 => hkeep y fun hy => hout y (by
      rw [inRange_iff (by omega)] at hy ⊢; omega) (inRegion htop h1 h2)
  -- the call's write lies outside the stack region, so the old relation moves to it
  have hM' : MatchAt C P AP symTab lo N
      { strip s with mem := Flat.Heap.writeBytes s.mem (p.eval s.frame) bs }
      { m with mem := mem' } fn f a j :=
    Comp.X64.matchAt_heap hM rfl rfl rfl rfl rfl rfl rfl rfl rfl (hF.wxorx hM.wx) hF
      (fun B hB => blockOk_keep (framesB_live hM.frames B hB) hF fun t ht => by
        have hpl := framesB_blocks (by omega) hM.frames B hB
        have hBt : (B.base + UInt64.ofNat t).toNat = B.base.toNat + t := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := t) (by omega),
            Nat.mod_eq_of_lt (by omega)]
        exact hreg _ (by omega) (by omega))
      fun y h1 h2 _ => (hreg y (by omega) h2).1
  have hwd' := hM'.sysMem hwin S1.sp hA.mem
  have hF2 : Memory.Frame mem' t2.mem := hA.mem.1
  have S := segSys (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (st := (O.st x O.res).map O.op)
    (b := O.memAt p 0 ++ (mv.map O.op ++ O.trapSI :: (O.st x O.res).map O.op))
    (by simp) S1 S2 (fun ho => by have := hown ho; omega) (seqAt_one_pos hl hil hT.code) hpc1
  have hpc2 : A.isa.pc t2.regs = a + UInt64.ofNat (f.labelOff (strip s).pc) +
      UInt64.ofNat (Asm.seqSize A ((O.memAt p 0 ++ mv.map O.op) ++ O.trapSI :: [])) := by
    rw [hA.pc, hpc1]; simp [Asm.seqSize_append, UInt64.add_assoc]
  have hext : Flat.extRun oracle "read" false [.word o, .outMem p l] s.frame s.mem s.world =
      (q.1.result, Flat.Heap.writeBytes s.mem (p.eval s.frame) bs, q.2) := by
    simp only [Flat.extRun, Flat.extOutArg, Flat.extWords, Flat.extBytes, Flat.extCaps, hq, ← hbs]
  have hR2 : Region t2.mem lo N := region_frame (region_frame hM.region hF) hF2
  rw [hE.cnt_readMem _ _ _ _ _ _ _ ⟨_, _, _, _, hsi⟩ hmv, ← Nat.add_assoc, ← Nat.add_assoc]
  -- the old simulation relates the state without lent blocks
  obtain ⟨m', r1, r2, r3, r4⟩ := sim_sys hO hl hil hM hC.sel.ok hC.blk hi hx hclob
    hE.st_res (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (by simp) hC.code S hpc2
    (hK1.trans hA.keeps) hE hext (fun _ _ => rfl) (hM'.memKeep hF2 hR2 hwd') hA.ok hw2
    (by rw [← hq]; simp [World.ask, hrun]) hv2
  -- the same code, run directly, keeps every byte outside the stack region
  obtain ⟨t3, h3, hF3, hout3⟩ := hO.sys_tail hl hil hM hC.sel.ok hx hE.st_res
    (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (by simp) hC.code S hpc2 hR2 hA.ok
    (by rw [hw2, ← hq]; simp [World.ask, hrun])
  obtain rfl : m' = t3 := congrArg Prod.fst (Option.some.inj (r1.symm.trans h3))
  obtain ⟨hexm, hexb⟩ := exec_ext (P := P) (costModel := costModel) (fn := fn) (x := x) hext
  -- outside the stack region the machine holds the call's memory
  have hout4 : ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m'.mem.bytes y = mem'.bytes y :=
    fun y hy => by rw [hout3 y hy, hA.mem.2 y (hnot y hy)]
  have hInB : ∀ y, Memory.InRange (p.eval s.frame) bs.length y →
      ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y := fun y hy => hout y (by
    rw [inRange_iff (by omega)] at hy ⊢; omega)
  have hin5 : ∀ y, Memory.InRange (p.eval s.frame) bs.length y →
      m'.mem.bytes y = ((Lin.exec costModel oracle P fn (.ext "read" false x [.word o, .outMem p l] none) s).getD s).mem y :=
    fun y hy => by rw [hexm, hout4 y (hInB y hy), hin3 y hy]
  have hout5 : ∀ y, ¬ Memory.InRange (p.eval s.frame) bs.length y →
      ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m'.mem.bytes y = m.mem.bytes y ∧
        ((Lin.exec costModel oracle P fn (.ext "read" false x [.word o, .outMem p l] none) s).getD s).mem y = s.mem y :=
    fun y hy hyR => ⟨by rw [hout4 y hyR, (hkeep y hy).1], by rw [hexm]; exact (hkeep y hy).2⟩
  refine ⟨_, by omega, by omega, m', r1, by rw [exec_strip, Option.getD_map] at r2; exact r2,
    hML.lent.store htop (by rw [hexb]) ((hF.trans hF2).trans hF3) hin5 hout5,
    fun hMO => MemOut.store hMO hin5 hout5, r3, r4⟩

end Ops

/-- A load or store case in a lent block (`LocalOkL`) is a case of `LocalOkKL` over the access
`lentAccess`: it takes exactly its count, keeps the stack pointer, and so passes no counted entry. -/
theorem LocalOkL.toKL {abi : Abi A.isa} {cnt : Lin.Fn → Lin.Instr → Nat} {pred : Lin.Instr → Prop}
    {own : Bool} (hl : A.isa.Laws) (h : LocalOkL abi C P AP symTab lo N cnt pred own) :
    LocalOkKL abi C P AP symTab lo N cnt lentAccess pred 0 (fun _ => True) own := by
  intro oracle costModel s m c fn f a j wr ins _ _ hML hi hp hacc
  obtain ⟨hpos, m', h1, h2, h3, h4⟩ := h oracle costModel s m c fn f a j wr ins hML hi hp hacc
  exact ⟨_, hpos, Nat.le_refl _, m', h1, ⟨_, (C.flex P).refl _, h2.base⟩, h2.lent, h3,
    RunAll.mono (fun _ hx => spWin_of_eq hx) h4.left, h4.map (quiet_of_keep hl h1) id⟩

end Millipede.Sel
