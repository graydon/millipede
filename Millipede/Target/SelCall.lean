module

public import Millipede.Target.SelExt
public import Millipede.Target.SelBr

@[expose] public section

/-!
# Calls and returns proved over an ISA's call operations

A call block saves the caller's location registers that the call must keep into the callee's
frame, stores the memory arguments while the caller's registers still hold its values, loads the
preserved register arguments, runs the parallel move of the caller-saved register arguments that
sit in caller-saved registers, loads the other caller-saved ones and transfers control to the
callee. The callee's entry sets up its frame. A return block puts the returned words into the
result registers, restores the caller's location registers from the running frame, frees the
frame and returns, and the caller's code after the call moves each returned word to its location.

`CallOps` names the pieces an ISA builds these blocks from. Its frame-addressing part stores into
and loads from the frame of a callee before the call (`pre`, `stC`, `ldC`), loads from the running
frame (`ldF`) and stores results into it (`resPre`, `stR`). Its linkage part is the transfer to
the callee (`xfer`), the entry sequence (`entry`) and the end of a return (`tail`). Three
predicates hand state from one piece to the next. `CBase` says the callee's frame is addressable,
`RaAt` says the machine is at the callee's entry with a given return address, and `RBase` says the
result stores are addressable. The laws say what each piece does to the machine state without
saying how, so a pushed return address and one in a link register both fit, and the transfers are
stated as machine runs of code placed in memory.

From the laws, this module proves once for every ISA that a return block followed by the
caller's moves of the returned words re-establishes the relation with the caller's activation
(`CallOps.Laws.run_retBlock`). The call block and the callee's entry are proved by the standard
convention's operations in Millipede/Target/SelAbi.lean.
-/

namespace Millipede.Sel

open Flat (Operand)

variable {A : Asm.Arch}

/-- The stack pointer of a state is at a stack word from `j` up to the top `N`. -/
def SpFrom (lo N j : Nat) (x : MState A.isa.Regs) : Prop :=
  ∃ i, j ≤ i ∧ i ≤ N ∧ A.isa.sp x.regs = wa lo i

/-- The laws of an ISA's call operations `CO` for the selector `D` of program `P`, the counts
`cnt` and the convention `C`. The selector builds the call and return blocks and the entry from
`CO`, the counts bound their lengths, and each piece runs as stated. The pieces before the
transfer and after the return are straight-line code, and the transfer, the entry and the end of
a return are machine runs of code placed in memory. -/
structure CallOps.Laws {O : Ops A} (CO : CallOps A O) (abi : Abi A.isa) (C : Conv A)
    (D : Selector A) (P : Lin.Prog) (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat) : Prop where
  sel_call : ∀ i pc fn g args d, D.instr P i pc fn (.call g args d) =
    CO.callBlock C.k C.c g args d (RegAlloc.Live.callKeep (C.live.live P) P i pc g d args)
      (RegAlloc.Live.liveIn (C.live.live P) g 0) P.funs[g]?
  sel_ret : ∀ i pc fn, D.instr P i pc fn .ret = CO.retBlock C.k C.c fn
  /-- The entry of a function with code. A function with no code is never entered by a call
  that the selected code makes. -/
  sel_entry : ∀ fn, fn.code ≠ [] → D.entry fn = CO.entry (C.lra fn) (frameW C.k C.c fn.frame)
  cnt_call : ∀ i pc fn g args d gf, P.funs[g]? = some gf →
    (CO.callOps C.k C.c gf.frame args (RegAlloc.Live.callKeep (C.live.live P) P i pc g d args)
      (RegAlloc.Live.liveIn (C.live.live P) g 0)).length + 1 +
      (CO.entry (C.lra gf) (frameW C.k C.c gf.frame)).length ≤ cnt i pc fn (.call g args d)
  cnt_ret : ∀ i pc fn rl d, CO.retLd C.k C.c fn.ret = some rl →
    (rl ++ CO.restores 0 (min C.k fn.frame) ++ CO.tail (C.lra fn) (frameW C.k C.c fn.frame)).length +
      ((CO.resPre d).length + CallOps.resFuel fn.ret.length) ≤ cnt i pc fn .ret
  retOff : ∀ i pc g args d, C.retOff P i pc g args d = Asm.seqSize A (CO.callIs C.k C.c g
    (calleeFrame P g) args (RegAlloc.Live.callKeep (C.live.live P) P i pc g d args)
    (RegAlloc.Live.liveIn (C.live.live P) g 0))
  /-- Frames, alignment and the clobber set of a call. The return address is in the word just
  above the frame's words. -/
  raW_eq : ∀ fn, C.raW fn = frameW C.k C.c fn.frame := by intro; rfl
  /-- A function's words are its save words and its slots. -/
  fw_eq : ∀ fn, C.fw fn = frameW C.k C.c fn.frame := by intro; rfl
  /-- The save words are a frame's first words. -/
  saveB_eq : ∀ fn, C.saveB fn = 0 := by intro; rfl
  /-- Slot `x` is frame word `x - c`, above the save words. -/
  slotB_eq : C.slotB = C.c := by rfl
  /-- The selector's flag of a function that keeps its return address in a register is the
  convention's, and every frame keeps a word for the return address. -/
  leaf_eq : ∀ fn, CO.leaf fn = C.lra fn := by intro; rfl
  fw_lt_next : ∀ fn, C.fw fn < C.next fn := by intro fn; exact Millipede.Sel.Conv.fw_lt_next _ (fn := fn) rfl
  ok_call : ∀ {a ag : UInt64} {lo j : Nat} {fn : Lin.Fn}, C.ok a lo j → C.fnAddr ag → C.next fn ≤ j →
    C.ok ag lo (j - C.next fn)
  ok_ret : ∀ {a addr : UInt64} {lo j : Nat} {fn : Lin.Fn}, C.ok a lo j → C.fnAddr addr →
    C.ok addr lo (j + C.next fn)
  ok_pc : ∀ {t : MState A.isa.Regs} {addr : UInt64} {fc : Asm.Fn A} {l : Nat} {b : List A.SInstr},
    C.fnAddr addr → A.isa.pc t.regs = addr + UInt64.ofNat (fc.labelOff l + Asm.seqSize A b) →
    O.Ok t
  kill_call : ∀ g args d x, C.k ≤ x → x < C.k + C.c → C.kill (.call g args d) x = true
  fnOk_ret : ∀ fn, D.fnOk fn = true → fn.ret.length ≤ CO.maxRet
  /-- Registers. -/
  tmpA_ld : O.ldOk CO.tmpA
  tmpA_ne : ∀ x, x < C.k + C.c → O.preg x ≠ CO.tmpA
  tmpR_ld : O.ldOk CO.tmpR
  tmpR_st : O.stOk CO.tmpR
  tmpR_ne : ∀ x, x < C.k + C.c → O.preg x ≠ CO.tmpR
  resR_ld : ∀ i, i < CO.maxRet → O.ldOk (CO.resR i)
  resR_st : ∀ i, i < CO.maxRet → O.stOk (CO.resR i)
  resR_inj : ∀ i i', i < CO.maxRet → i' < CO.maxRet → CO.resR i = CO.resR i' → i = i'
  resR_tmp : ∀ i, i < CO.maxRet → CO.resR i ≠ CO.tmpR
  resR_ne : ∀ i x, i < CO.maxRet → x < C.k → CO.resR i ≠ O.preg x
  preg_st : ∀ x, x < C.k → O.stOk (O.preg x)
  srcA_st : ∀ o, O.stOk (CO.srcA o).2
  cb_preg : ∀ x, x < C.k + C.c → O.preg x ∉ CO.cbRegs
  cb_r0 : O.r0 ∉ CO.cbRegs
  cb_tmpA : CO.tmpA ∉ CO.cbRegs
  /-- Every piece of straight-line code falls through and keeps the stack pointer. -/
  straight_pre : ∀ oracle W, ∀ i ∈ CO.pre W, StraightC C abi oracle i
  straight_stC : ∀ oracle W x r, O.stOk r → ∀ i ∈ CO.stC W x r, StraightC C abi oracle i
  straight_ldC : ∀ oracle W x r, O.ldOk r → ∀ i ∈ CO.ldC W x r, StraightC C abi oracle i
  straight_ldF : ∀ oracle x r, O.ldOk r → ∀ i ∈ CO.ldF x r, StraightC C abi oracle i
  straight_srcA : ∀ oracle o, ∀ i ∈ (CO.srcA o).1, StraightC C abi oracle i
  straight_resPre : ∀ oracle d, ∀ i ∈ CO.resPre d, StraightC C abi oracle i
  straight_stR : ∀ oracle d x r, O.stOk r → ∀ i ∈ CO.stR d x r, StraightC C abi oracle i
  /-- A move after a call is one instruction. -/
  len_mv : ∀ d r, (O.mv d r).length ≤ 1
  len_stR : ∀ d x r, (CO.stR d x r).length ≤ 1
  /-- The callee's frame, addressed before the call. -/
  run_pre : ∀ {oracle lo N j'} {gf : Lin.Fn} {t : MState A.isa.Regs}, D.fnOk gf = true →
    A.isa.sp t.regs = wa lo (j' + C.next gf) → j' + C.next gf ≤ N →
    Region t.mem lo N → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (CO.pre (frameW C.k C.c gf.frame)) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      CO.CBase lo j' (frameW C.k C.c gf.frame) t'.regs ∧
      ∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)
  cbase_keep : ∀ {lo j' W} {t t' : A.isa.Regs}, CO.CBase lo j' W t → A.isa.sp t' = A.isa.sp t →
    (∀ r ∈ CO.cbRegs, O.get t' r = O.get t r) → CO.CBase lo j' W t'
  rbase_keep : ∀ {lo jc d} {t t' : A.isa.Regs}, CO.RBase lo jc d t → A.isa.sp t' = A.isa.sp t →
    (∀ r, r ≠ CO.tmpR → (∀ x, x < C.k + C.c → O.preg x ≠ r) → O.get t' r = O.get t r) →
    CO.RBase lo jc d t'
  run_stC : ∀ {oracle lo N j' W x r} {t : MState A.isa.Regs}, CO.CBase lo j' W t.regs → x < W →
    j' + W < N → Region t.mem lo N → t.world.halted = false → O.Ok t → O.stOk r →
    ∃ t', runIs abi oracle (CO.stC W x r) t = some t' ∧ t'.world = t.world ∧
      Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧ Region t'.mem lo N ∧
      (∀ q, q < N → word t'.mem lo q = if q = j' + x then O.get t.regs r else word t.mem lo q) ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ CO.CBase lo j' W t'.regs ∧
      ∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)
  run_ldC : ∀ {oracle lo N j' W x r} {t : MState A.isa.Regs}, CO.CBase lo j' W t.regs → x < W →
    j' + W < N → Region t.mem lo N → t.world.halted = false → O.Ok t → O.ldOk r →
    ∃ t', runIs abi oracle (CO.ldC W x r) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs r = word t.mem lo (j' + x) ∧
      ∀ r', r' ≠ r → O.get t'.regs r' = O.get t.regs r'
  /-- The running frame. -/
  run_ldF : ∀ {oracle lo N j x r} {a : UInt64} {fn : Lin.Fn} {t : MState A.isa.Regs}, D.fnOk fn = true →
    x < fn.frame → A.isa.sp t.regs = wa lo j → C.ok a lo j → j + x < N → Region t.mem lo N →
    t.world.halted = false → O.Ok t → O.ldOk r →
    ∃ t', runIs abi oracle (CO.ldF x r) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs r = word t.mem lo (j + x) ∧
      ∀ r', r' ≠ r → O.get t'.regs r' = O.get t.regs r'
  run_ldI : ∀ {oracle r w} {t : MState A.isa.Regs}, O.ldOk r → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (O.ld r (.imm w)) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs r = w ∧
      ∀ r', r' ≠ r → O.get t'.regs r' = O.get t.regs r'
  run_srcA : ∀ {oracle AP symTab lo N s m fn f a j} {t : MState A.isa.Regs} {o : Operand},
    MatchAt C P AP symTab lo N s m fn f a j → D.fnOk fn = true → Lin.OpsBelow [o] fn.frame →
    Region t.mem lo N → (∀ i, j ≤ i → i < N → word t.mem lo i = word m.mem lo i) →
    A.isa.sp t.regs = A.isa.sp m.regs → t.world.halted = false → O.Ok t →
    O.KeepsOp (C.k + C.c) o m.regs t.regs →
    ∃ t', runIs abi oracle (CO.srcA o).1 t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs (CO.srcA o).2 = o.eval s.frame ∧
      ∀ r', r' ≠ O.r0 → O.get t'.regs r' = O.get t.regs r'
  run_resPre : ∀ {oracle lo N jc d} {a : UInt64} {fa : Lin.Fn} {t : MState A.isa.Regs}, fa ∈ P.funs →
    D.fnOk fa = true → A.isa.sp t.regs = wa lo jc → C.ok a lo jc → jc + frameW C.k C.c fa.frame ≤ N →
    Region t.mem lo N → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (CO.resPre d) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ CO.RBase lo jc d t'.regs ∧
      (∀ i, i < CO.maxRet → O.get t'.regs (CO.resR i) = O.get t.regs (CO.resR i)) ∧
      ∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)
  run_stR : ∀ {oracle lo N jc d x r} {fa : Lin.Fn} {t : MState A.isa.Regs}, fa ∈ P.funs →
    D.fnOk fa = true → CO.RBase lo jc d t.regs → A.isa.sp t.regs = wa lo jc → C.k + C.c ≤ x →
    d ≤ x → x < d + CO.maxRet → x < fa.frame → jc + frameW C.k C.c fa.frame ≤ N →
    Region t.mem lo N → t.world.halted = false → O.Ok t → O.stOk r →
    ∃ t', runIs abi oracle (CO.stR d x r) t = some t' ∧ t'.world = t.world ∧
      Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧ Region t'.mem lo N ∧
      (∀ q, q < N → word t'.mem lo q =
        if q = jc + x - C.slotB then O.get t.regs r else word t.mem lo q) ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ CO.RBase lo jc d t'.regs ∧
      ∀ r', O.get t'.regs r' = O.get t.regs r'
  /-- A transfer to a callee is in memory only when the callee's symbol is assigned. -/
  xfer_sym : ∀ {m : Memory} {refAddr : Asm.Ref → Option UInt64} {p : UInt64} {g : Nat},
    SeqAt m refAddr p [CO.xfer g] → ∃ ag, refAddr (.sym (fnSym g)) = some ag
  /-- The transfer to a callee, its entry and the end of a return, as machine runs. -/
  run_xfer : ∀ {oracle lo N j' W} {F : Lin.Fn} {g cy} {ag p : UInt64} {refAddr : Asm.Ref → Option UInt64}
      {t : MState A.isa.Regs}, CO.CBase lo j' W t.regs → SeqAt t.mem refAddr p [CO.xfer g] →
    refAddr (.sym (fnSym g)) = some ag → A.isa.pc t.regs = p → frameW C.k C.c F.frame = W →
    j' + C.next F ≤ N → Region t.mem lo N →
    t.mem.WxorX → t.world.halted = false → O.Ok t →
    ∃ t', Leg abi oracle (SpFrom lo N j') t cy 1 t' ∧ A.isa.pc t'.regs = ag ∧
      CO.RaAt lo j' W t' (p + UInt64.ofNat (Asm.seqSize A [CO.xfer g])) ∧ t'.world = t.world ∧
      Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧ Region t'.mem lo N ∧
      (∀ q, q < N → q ≠ j' + W → word t'.mem lo q = word t.mem lo q) ∧
      (∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)) ∧
      ∀ symTab, C.regOk symTab t.regs → C.regOk symTab t'.regs
  run_entry : ∀ {oracle lo N j' W} {F : Lin.Fn} {cy} {symTab : String → Option UInt64} {ra p : UInt64}
      {refAddr : Asm.Ref → Option UInt64} {t : MState A.isa.Regs}, CO.RaAt lo j' W t ra →
    SeqAt t.mem refAddr p (CO.entry (C.lra F) W) → (∀ s, refAddr (.sym s) = symTab s) → A.isa.pc t.regs = p →
    C.fnAddr p → C.ok p lo j' → frameW C.k C.c F.frame = W → j' + C.next F ≤ N → Region t.mem lo N → t.mem.WxorX → t.world.halted = false →
    ∃ t', Leg abi oracle (SpFrom lo N j') t cy (CO.entry (C.lra F) W).length t' ∧
      A.isa.pc t'.regs = p + UInt64.ofNat (Asm.seqSize A (CO.entry (C.lra F) W)) ∧
      A.isa.sp t'.regs = wa lo j' ∧
      (if C.lra F then C.ra t'.regs else word t'.mem lo (j' + W)) = ra ∧ t'.world = t.world ∧
      Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧ Region t'.mem lo N ∧
      (∀ q, q < N → q ≠ j' + W → word t'.mem lo q = word t.mem lo q) ∧
      (∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)) ∧
      C.regOk symTab t'.regs
  tail_ne : ∀ L W, CO.tail L W ≠ []
  /-- The return tail reaches the saved return address `ra`, which is one where `Ok` holds. -/
  run_tail : ∀ {oracle lo N j cy} {ra : UInt64} {fn : Lin.Fn} {code : List UInt8}
      {t : MState A.isa.Regs} {a : UInt64}, D.fnOk fn = true → A.isa.sp t.regs = wa lo j →
    C.ok a lo j → j + C.next fn ≤ N →
    (if C.lra fn then C.ra t.regs else word t.mem lo (j + frameW C.k C.c fn.frame)) = ra →
    Asm.encodeAll A.isa (CO.tail (C.lra fn) (frameW C.k C.c fn.frame)) = some code →
    t.mem.CodeAt (A.isa.pc t.regs) code → t.mem.WxorX → Region t.mem lo N →
    t.world.halted = false → O.Ok t → (∀ t' : MState A.isa.Regs, A.isa.pc t'.regs = ra → O.Ok t') →
    ∃ t', Leg abi oracle (SpFrom lo N j) t cy (CO.tail (C.lra fn) (frameW C.k C.c fn.frame)).length t' ∧
      A.isa.pc t'.regs = ra ∧ A.isa.sp t'.regs = wa lo (j + C.next fn) ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧
      (∀ i, i < CO.maxRet → O.get t'.regs (CO.resR i) = O.get t.regs (CO.resR i)) ∧
      (∀ y, y < C.k → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)) ∧
      ∀ symTab, C.regOk symTab t.regs → C.regOk symTab t'.regs
  /-- A call saves every register location below the callee's frame size. -/
  full : C.Full := by intro _ _ _ h1 h2; exact decide_eq_true (Nat.lt_min.2 ⟨h1, h2⟩)

/-- What a run of stores into the region keeps of a state: the world, the region, the
permissions and every byte below the region. -/
structure Stored (lo N : Nat) (t t' : MState A.isa.Regs) : Prop where
  world : t'.world = t.world
  frame : Memory.Frame t.mem t'.mem
  low : LowSame lo t.mem t'.mem
  region : Region t'.mem lo N

theorem Stored.refl {lo N : Nat} {t : MState A.isa.Regs} (hR : Region t.mem lo N) :
    Stored lo N t t :=
  ⟨rfl, Memory.Frame.refl _, LowSame.refl _ _, hR⟩

theorem Stored.trans {lo N : Nat} {t₁ t₂ t₃ : MState A.isa.Regs} (h₁ : Stored lo N t₁ t₂)
    (h₂ : Stored lo N t₂ t₃) : Stored lo N t₁ t₃ :=
  ⟨h₂.world.trans h₁.world, h₁.frame.trans h₂.frame, h₁.low.trans h₂.low, h₂.region⟩

theorem Stored.of_eq {lo N : Nat} {t t' : MState A.isa.Regs} (hR : Region t.mem lo N)
    (hm : t'.mem = t.mem) (hw : t'.world = t.world) : Stored lo N t t' :=
  ⟨hw, hm ▸ Memory.Frame.refl _, LowSame.of_eq hm, hm ▸ hR⟩

/-- The laws of the result-move pieces `RO`, for the selector `D` of program `P` and the
convention `C`. -/
structure ResOps.Laws {O : Ops A} (RO : ResOps A O) (abi : Abi A.isa) (C : Conv A)
    (D : Selector A) (P : Lin.Prog) : Prop where
  tmpR_ld : O.ldOk RO.tmpR
  tmpR_st : O.stOk RO.tmpR
  tmpR_ne : ∀ x, x < C.k + C.c → O.preg x ≠ RO.tmpR
  resR_ld : ∀ i, i < RO.maxRet → O.ldOk (RO.resR i)
  resR_st : ∀ i, i < RO.maxRet → O.stOk (RO.resR i)
  resR_inj : ∀ i i', i < RO.maxRet → i' < RO.maxRet → RO.resR i = RO.resR i' → i = i'
  resR_tmp : ∀ i, i < RO.maxRet → RO.resR i ≠ RO.tmpR
  resR_ne : ∀ i x, i < RO.maxRet → x < C.k → RO.resR i ≠ O.preg x
  straight_resPre : ∀ oracle d, ∀ i ∈ RO.resPre d, StraightC C abi oracle i
  straight_stR : ∀ oracle d x r, O.stOk r → ∀ i ∈ RO.stR d x r, StraightC C abi oracle i
  /-- A move after a call is one instruction. -/
  len_mv : ∀ d r, (O.mv d r).length ≤ 1
  len_stR : ∀ d x r, (RO.stR d x r).length ≤ 1
  rbase_keep : ∀ {lo jc d} {t t' : A.isa.Regs}, RO.RBase lo jc d t → A.isa.sp t' = A.isa.sp t →
    (∀ r, r ≠ RO.tmpR → (∀ x, x < C.k + C.c → O.preg x ≠ r) → O.get t' r = O.get t r) →
    RO.RBase lo jc d t'
  run_resPre : ∀ {oracle lo N jc d} {a : UInt64} {fa : Lin.Fn} {t : MState A.isa.Regs}, fa ∈ P.funs →
    D.fnOk fa = true → A.isa.sp t.regs = wa lo jc → C.ok a lo jc → jc + frameW C.k C.c fa.frame ≤ N →
    Region t.mem lo N → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (RO.resPre d) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ RO.RBase lo jc d t'.regs ∧
      (∀ i, i < RO.maxRet → O.get t'.regs (RO.resR i) = O.get t.regs (RO.resR i)) ∧
      ∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)
  run_stR : ∀ {oracle lo N jc d x r} {fa : Lin.Fn} {t : MState A.isa.Regs}, fa ∈ P.funs →
    D.fnOk fa = true → RO.RBase lo jc d t.regs → A.isa.sp t.regs = wa lo jc → C.k + C.c ≤ x →
    d ≤ x → x < d + RO.maxRet → x < fa.frame → jc + frameW C.k C.c fa.frame ≤ N →
    Region t.mem lo N → t.world.halted = false → O.Ok t → O.stOk r →
    ∃ t', runIs abi oracle (RO.stR d x r) t = some t' ∧ t'.world = t.world ∧
      Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧ Region t'.mem lo N ∧
      (∀ q, q < N → word t'.mem lo q =
        if q = jc + x - C.slotB then O.get t.regs r else word t.mem lo q) ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ RO.RBase lo jc d t'.regs ∧
      ∀ r', O.get t'.regs r' = O.get t.regs r'

namespace CallOps

variable {O : Ops A} {CO : CallOps A O} {abi : Abi A.isa} {C : Conv A} {D : Selector A}
  {P : Lin.Prog} {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat}
  {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat}
  {AP : Asm.Prog A} {symTab : String → Option UInt64} {lo N : Nat}

/-! ## The return sequence -/

/-- The restores load the `n` location registers from `x` on from the running frame's words from
`j + x` on, and keep every other register. -/
theorem Laws.run_restores (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt') {oracle : Oracle}
    {fn : Lin.Fn} (hok : D.fnOk fn = true) {j : Nat} {a : UInt64} (hokj : C.ok a lo j) :
    ∀ (n x : Nat) (t : MState A.isa.Regs), Region t.mem lo N → A.isa.sp t.regs = wa lo j →
    t.world.halted = false → O.Ok t → x + n ≤ min C.k fn.frame → j + x + n ≤ N →
    ∃ t', runIs abi oracle (CO.restores x n) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      (∀ l, l < n → O.get t'.regs (O.preg (x + l)) = word t.mem lo (j + x + l)) ∧
      ∀ r, (∀ l, l < n → r ≠ O.preg (x + l)) → O.get t'.regs r = O.get t.regs r
  | 0, _, t, _, _, _, hOk, _, _ => ⟨t, rfl, rfl, rfl, rfl, hOk, fun _ h => absurd h (by omega),
      fun _ _ => rfl⟩
  | n + 1, x, t, hR, hsp, hh, hOk, hx, hxN => by
    obtain ⟨t₁, h1, m1, w1, sp1, ok1, v1, k1⟩ := hL.run_ldF (oracle := oracle) (x := x) (r := O.preg x) hok
      (by omega) hsp hokj (by omega) hR hh hOk (hO.ld_preg x (by omega))
    obtain ⟨t', h2, m2, w2, sp2, ok2, v2, k2⟩ := Laws.run_restores hL hO hok hokj n (x + 1) t₁
      (m1 ▸ hR) (sp1.trans hsp) (w1 ▸ hh) ok1 (by omega) (by omega)
    refine ⟨t', by rw [restores, runIs_append, h1, Option.bind_some, h2], m2.trans m1, w2.trans w1,
      sp2.trans sp1, ok2, fun l hl => ?_, fun r hr => ?_⟩
    · cases l with
      | zero =>
        rw [k2 _ fun l' _ e' => by
          have := hO.preg_inj _ _ (by omega) (by omega) e'; omega]
        simp only [Nat.add_zero]; exact v1
      | succ l =>
        rw [show x + (l + 1) = x + 1 + l by omega, v2 l (by omega), m1]; congr 1; omega
    · rw [k2 r fun l hl => by
        have := hr (l + 1) (by omega); rwa [show x + (l + 1) = x + 1 + l by omega] at this]
      exact k1 r (by have := hr 0 (by omega); rwa [Nat.add_zero] at this)


/-- The code of the restores is straight-line code. -/
theorem Laws.straight_restores (hO : O.Laws abi C D cnt') (hL : CO.Laws abi C D P cnt) (oracle : Oracle) :
    ∀ (x n : Nat), x + n ≤ C.k → ∀ i ∈ CO.restores x n, StraightC C abi oracle i
  | _, 0, _ => by simp [restores]
  | x, n + 1, h => by
    simp only [restores, List.forall_mem_append]
    exact ⟨hL.straight_ldF oracle _ _ (hO.ld_preg x (by omega)), Laws.straight_restores hO hL oracle (x + 1) n (by omega)⟩

/-- A parallel move through `tmp` of some of the moves of the operands `os` of the running frame
into the registers `res (b + i)`, the code of the standard convention's argument moves, sets the
destination of each move it makes to its operand and changes no other register but `tmp`. -/
theorem _root_.Millipede.Sel.run_ldMovesSub (hO : O.Laws abi C D cnt') (hE : O.ExtLaws abi C D cnt')
    {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64}
    {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {res : Nat → O.Reg}
    {tmp : O.Reg} {b : Nat} {os : List Operand} (hbelow : Lin.OpsBelow os fn.frame)
    (hld : ∀ i, i < os.length → O.ldOk (res (b + i)))
    (hinj : ∀ i i', i < os.length → i' < os.length → res (b + i) = res (b + i') → i = i')
    (htmp : ∀ i, i < os.length → res (b + i) ≠ tmp) (htld : O.ldOk tmp)
    {ms : List (Place O.Reg × Place O.Reg)}
    (hsub : ms.Sublist (Sel.retMoves res (O.place (C.k + C.c)) b os)) {fuel : Nat}
    {rl : List A.isa.Instr} (hrl : (PMove.seq (.inl tmp) fuel ms).map (·.flatMap O.emit) = some rl) :
    ∃ t', runIs abi oracle rl m = some t' ∧ (∀ i ∈ rl, StraightC C abi oracle i) ∧ t'.mem = m.mem ∧
      t'.world = m.world ∧ A.isa.sp t'.regs = A.isa.sp m.regs ∧ O.Ok t' ∧
      (∀ r, (∀ q, q < os.length → r ≠ res (b + q)) → r ≠ tmp →
        O.get t'.regs r = O.get m.regs r) ∧
      ∀ q, q < os.length →
        (.inl (res (b + q)), O.place (C.k + C.c) (os[q]?.getD (.imm 0))) ∈ ms →
        O.get t'.regs (res (b + q)) = (os.map (Operand.eval s.frame)).getD q 0 := by
  simp only [Option.map_eq_some_iff] at hrl
  obtain ⟨l, hseq, rfl⟩ := hrl
  have hmem : ∀ {p : Place O.Reg × Place O.Reg}, p ∈ ms → ∃ i, i < os.length ∧
        p = (.inl (res (b + i)), O.place (C.k + C.c) (os[i]?.getD (.imm 0))) :=
    fun hp => (Sel.mem_retMoves b os).1 (hsub.subset hp)
  have hget : ∀ i, i < os.length → Lin.OpsBelow [os[i]?.getD (.imm 0)] fn.frame :=
    fun i hi y hy => hbelow y (by
      simp only [List.mem_singleton] at hy
      rw [hy, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
  have hms : ∀ p ∈ ms, O.EmitOk (C.k + C.c) fn.frame p := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := hmem hp
    exact ⟨⟨_, rfl, hld _ hi⟩, Ops.emitOk_place (O := O) (hget i hi)⟩
  have hnd := (hsub.map (·.1)).nodup (Sel.retMoves_nodup (res := res) (O.place (C.k + C.c)) b os
    fun x y h1 h2 h3 h4 he => by
      have := hinj (x - b) (y - b) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h3]; exact he)
      omega)
  have ht : ∀ p ∈ ms, p.1 ≠ .inl tmp :=
    fun p hp e => by
      obtain ⟨i, hi, rfl⟩ := hmem hp
      exact htmp _ hi (Sum.inl.inj e)
  obtain ⟨hl, t', h1, hm1, hw1, hsp1, hOk1, hv1⟩ := hE.run_seq hO hM hok htld hseq hms hnd ht
    rfl rfl hM.halted (hO.ok_match hM)
  refine ⟨t', h1, hE.straight_emit hO oracle l hl, hm1, hw1, hsp1, hOk1, fun r hr ht' => ?_,
    fun i hi hm => ?_⟩
  · refine (hv1 r ht').trans ((PMove.par_of_not _ fun s' hs => ?_).trans rfl)
    obtain ⟨i, hi, he⟩ := hmem hs
    exact hr i hi (Sum.inl.inj (Prod.mk.inj he).1)
  · refine (hv1 _ (htmp i hi)).trans ((PMove.par_of_mem hnd _ hm).trans ?_)
    refine (hO.view_place hM (hget i hi) ((Ops.Keeps.refl _).op _)).trans ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- One parallel move of the operands `os` of the running frame into the registers `res (b + i)`
through `tmp`, the code of `retLd`, sets each of those registers to its operand and changes no
other register but `tmp`. -/
theorem _root_.Millipede.Sel.run_ldMoves (hO : O.Laws abi C D cnt') (hE : O.ExtLaws abi C D cnt') {oracle : Oracle}
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {res : Nat → O.Reg}
    {tmp : O.Reg} {b : Nat} {os : List Operand} (hbelow : Lin.OpsBelow os fn.frame)
    (hld : ∀ i, i < os.length → O.ldOk (res (b + i)))
    (hinj : ∀ i i', i < os.length → i' < os.length → res (b + i) = res (b + i') → i = i')
    (htmp : ∀ i, i < os.length → res (b + i) ≠ tmp) (htld : O.ldOk tmp) {rl : List A.isa.Instr}
    (hrl : (PMove.seq (.inl tmp) (2 * os.length + 1)
      (Sel.retMoves res (O.place (C.k + C.c)) b os)).map (·.flatMap O.emit) = some rl) :
    ∃ t', runIs abi oracle rl m = some t' ∧ (∀ i ∈ rl, StraightC C abi oracle i) ∧ t'.mem = m.mem ∧
      t'.world = m.world ∧ A.isa.sp t'.regs = A.isa.sp m.regs ∧ O.Ok t' ∧
      (∀ r, (∀ q, q < os.length → r ≠ res (b + q)) → r ≠ tmp →
        O.get t'.regs r = O.get m.regs r) ∧
      ∀ q, q < os.length →
        O.get t'.regs (res (b + q)) = (os.map (Operand.eval s.frame)).getD q 0 := by
  obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    Sel.run_ldMovesSub hO hE hM hok hbelow hld hinj htmp htld (List.Sublist.refl _) hrl
  exact ⟨t', h1, h2, h3, h4, h5, h6, h7, fun q hq => h8 q hq ((Sel.mem_retMoves b os).2 ⟨q, hq, rfl⟩)⟩

/-- The code of `retLd` puts the returned operands into the result registers by one parallel
move and changes no other register but `tmpR`. -/
theorem Laws.run_retLd (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true)
    (hbelow : Lin.OpsBelow fn.ret fn.frame) {rl : List A.isa.Instr}
    (hrl : CO.retLd C.k C.c fn.ret = some rl) :
    ∃ t', runIs abi oracle rl m = some t' ∧ (∀ i ∈ rl, StraightC C abi oracle i) ∧ t'.mem = m.mem ∧
      t'.world = m.world ∧ A.isa.sp t'.regs = A.isa.sp m.regs ∧ O.Ok t' ∧
      (∀ r, (∀ q, q < fn.ret.length → r ≠ CO.resR q) → r ≠ CO.tmpR →
        O.get t'.regs r = O.get m.regs r) ∧
      ∀ q, q < fn.ret.length →
        O.get t'.regs (CO.resR q) = (fn.ret.map (Operand.eval s.frame)).getD q 0 := by
  have hret := hL.fnOk_ret fn hok
  obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8⟩ := run_ldMoves (b := 0) hO hE hM hok hbelow
    (fun i hi => hL.resR_ld _ (by omega))
    (fun i i' hi hi' he => hL.resR_inj i i' (by omega) (by omega) (by simpa using he))
    (fun i hi => hL.resR_tmp _ (by omega)) hL.tmpR_ld hrl
  exact ⟨t', h1, h2, h3, h4, h5, h6, fun r hr => h7 r fun q hq => by simpa using hr q hq,
    fun q hq => by simpa using h8 q hq⟩

end CallOps

/-! ## The moves of the returned words after a call -/

namespace ResOps

variable {O : Ops A} {RO : ResOps A O} {abi : Abi A.isa} {C : Conv A} {D : Selector A}
  {P : Lin.Prog} {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat} {lo N : Nat}

variable (O) in
/-- The values at the places of the moves after a call, with the caller's frame at word `jc`: a
register's, or the word of slot `x`, which is frame word `x - c`. -/
def resView (c lo jc : Nat) (t : MState A.isa.Regs) : Place O.Reg → UInt64
  | .inl r => O.get t.regs r
  | .inr (.slot x) => word t.mem lo (jc + x - c)
  | .inr (.imm _) => 0

/-- The places whose values `resView` follows: every register, and a slot whose word lies in
the region. -/
def ResOk {R : Type} (c N jc : Nat) : Place R → Prop
  | .inl _ => True
  | .inr (.slot x) => c ≤ x ∧ jc + x - c < N
  | .inr (.imm _) => False

variable (RO C) in
/-- The places the moves after a call into the locations from `d` on of a frame of `F` slots
write: `tmpR` or a location's register, or the slot of such a location beyond the register
locations. -/
def ResDst (d F : Nat) : Place O.Reg → Prop
  | .inl r => O.ldOk r ∧ (r = RO.tmpR ∨ ∃ x, x < C.k + C.c ∧ O.preg x = r)
  | .inr (.slot x) => C.k + C.c ≤ x ∧ d ≤ x ∧ x < d + RO.maxRet ∧ x < F
  | .inr (.imm _) => False

/-- Running the moves `l` after a call, copies into registers and stores of registers into
slots, follows `PMove.run` on the places `ResOk` admits and changes no other word. -/
theorem Laws.run_emitW (hL : RO.Laws abi C D P) (hE : O.ExtLaws abi C D cnt')
    {oracle : Oracle} {jc d : Nat} {fa : Lin.Fn} (hfa : fa ∈ P.funs) (hok : D.fnOk fa = true)
    (hN : jc + frameW C.k C.c fa.frame ≤ N) :
    ∀ (l : List (Place O.Reg × Place O.Reg)) (t : MState A.isa.Regs),
    (∀ p ∈ l, RO.ResDst C d fa.frame p.1 ∧ ∃ r, p.2 = .inl r ∧ O.stOk r) →
    RO.RBase lo jc d t.regs → Region t.mem lo N → A.isa.sp t.regs = wa lo jc →
    t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (l.flatMap (RO.emitW d)) t = some t' ∧ Stored lo N t t' ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ RO.RBase lo jc d t'.regs ∧
      (∀ q, q < N → (∀ x s, (Sum.inr (Operand.slot x), s) ∈ l → q ≠ jc + x - C.slotB) →
        word t'.mem lo q = word t.mem lo q) ∧
      ∀ p, ResOk C.slotB N jc p → resView O C.slotB lo jc t' p = PMove.run (resView O C.slotB lo jc t) l p
  | [], t, _, hB, hR, _, _, hOk =>
    ⟨t, rfl, Stored.refl hR, rfl, hOk, hB, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | (p1, p2) :: l, t, hl, hB, hR, hsp, hh, hOk => by
    obtain ⟨hd, r, hr, hrs⟩ := hl _ List.mem_cons_self
    simp only at hd hr; subst hr
    have one : ∃ t₁, runIs abi oracle (RO.emitW d (p1, .inl r)) t = some t₁ ∧ Stored lo N t t₁ ∧
        A.isa.sp t₁.regs = A.isa.sp t.regs ∧ O.Ok t₁ ∧ RO.RBase lo jc d t₁.regs ∧
        (∀ q, q < N → (∀ x, p1 = .inr (.slot x) → q ≠ jc + x - C.slotB) →
          word t₁.mem lo q = word t.mem lo q) ∧
        ∀ p, ResOk C.slotB N jc p →
          resView O C.slotB lo jc t₁ p = PMove.step (resView O C.slotB lo jc t) p1 (.inl r) p := by
      rcases p1 with d' | o
      · obtain ⟨hd1, hd2⟩ := hd
        obtain ⟨t₁, h1, m1, w1, sp1, ok1, v1, k1⟩ := hE.run_mv (oracle := oracle) (r := r) hd1 hh hOk
        refine ⟨t₁, h1, Stored.of_eq hR m1 w1, sp1, ok1,
          hL.rbase_keep hB sp1 fun r' h1' h2' => k1 r' ?_, fun q _ _ => by rw [m1],
          fun p _ => ?_⟩
        · rintro rfl
          rcases hd2 with rfl | ⟨x, hx, rfl⟩
          · exact h1' rfl
          · exact h2' x hx rfl
        rcases p with q | o
        · simp only [resView, PMove.step, Sum.inl.injEq]
          split
          · rename_i he; subst he; exact v1
          · exact k1 q ‹_›
        · cases o <;> simp [resView, PMove.step, m1]
      · rcases o with x | w
        · obtain ⟨hx1, hx2, hx3, hx4⟩ := hd
          obtain ⟨t₁, h1, w1, hF1, hl1, hR1, hq1, hsp1, hOk1, hB1, hr1⟩ := hL.run_stR (oracle := oracle)
            (r := r) hfa hok hB hsp hx1 hx2 hx3 hx4 hN hR hh hOk hrs
          refine ⟨t₁, h1, ⟨w1, hF1, hl1, hR1⟩, hsp1, hOk1, hB1,
            fun q hq hne => by rw [hq1 q hq, ite_eq_right (hne x rfl)], fun p hp => ?_⟩
          rcases p with q | o
          · simp [resView, PMove.step, hr1]
          · rcases o with x' | w
            · obtain ⟨h1', h2'⟩ := hp
              simp only [resView, PMove.step, Sum.inr.injEq, Operand.slot.injEq]
              rw [hq1 _ h2']
              by_cases hx : x' = x
              · subst hx; simp
              · rw [ite_eq_right (by have := C.slotB_le; omega), ite_eq_right hx]
            · cases hp
        · cases hd
    obtain ⟨t₁, h1, hS1, sp1, ok1, hB1, hq1, hv1⟩ := one
    obtain ⟨t', h2, hS2, sp2, ok2, hB2, hq2, hv2⟩ := Laws.run_emitW hL hE hfa hok hN l t₁
      (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hB1 hS1.region (sp1.trans hsp)
      (hS1.world ▸ hh) ok1
    refine ⟨t', by rw [List.flatMap_cons, runIs_append, h1, Option.bind_some, h2], hS1.trans hS2,
      sp2.trans sp1, ok2, hB2, fun q hq hne => ?_, fun p hp => ?_⟩
    · rw [hq2 q hq fun x s hs => hne x s (List.mem_cons_of_mem _ hs),
        hq1 q hq fun x he => hne x (.inl r) (by rw [← he]; exact List.mem_cons_self)]
    · rw [hv2 p hp]
      exact PMove.run_congr (G := ResOk C.slotB N jc) l
        (fun q hq => by obtain ⟨-, r', h, -⟩ := hl q (List.mem_cons_of_mem _ hq); rw [h]; trivial)
        hv1 p hp

/-- Each move of the sequentialised result moves writes a place `ResDst` admits, from a
register that may be stored. -/
theorem Laws.resMoves_dst (hL : RO.Laws abi C D P) (hO : O.Laws abi C D cnt') {d n : Nat}
    {fa : Lin.Fn} {l : List (Place O.Reg × Place O.Reg)}
    (hseq : PMove.seq (Sum.inl RO.tmpR) (CallOps.resFuel n)
      (resMoves RO.resR (O.place (C.k + C.c)) d 0 n) = some l)
    (hdn : d + n ≤ fa.frame) (hn : n ≤ RO.maxRet) :
    ∀ p ∈ l, RO.ResDst C d fa.frame p.1 ∧ ∃ r, p.2 = .inl r ∧ O.stOk r := by
  have hmem : ∀ {p : Place O.Reg × Place O.Reg},
      p ∈ Sel.resMoves RO.resR (O.place (C.k + C.c)) d 0 n ↔ ∃ i, i < n ∧
        p = (O.place (C.k + C.c) (.slot (d + 0 + i)), .inl (RO.resR (0 + i))) :=
    Sel.mem_resMoves 0 n
  have hpl : ∀ x, O.place (C.k + C.c) (.slot x) =
      if x < C.k + C.c then .inl (O.preg x) else .inr (.slot x) := fun _ => rfl
  intro p hp
  constructor
  · rcases PMove.seq_dst _ hseq p hp with h | ⟨q, hq, he⟩
    · rw [h]; exact ⟨hL.tmpR_ld, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := hmem.1 hq
      rw [← he]; simp only [hpl]
      split
      · exact ⟨hO.ld_preg _ ‹_›, Or.inr ⟨_, ‹_›, rfl⟩⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases PMove.seq_src _ hseq p hp with h | ⟨q, hq, he⟩
    · exact ⟨RO.tmpR, h, hL.tmpR_st⟩
    · obtain ⟨i, hi, rfl⟩ := hmem.1 hq
      exact ⟨_, he.symm, hL.resR_st _ (by omega)⟩

/-- Each move after a call becomes at most one instruction. -/
theorem Laws.emitW_length (hL : RO.Laws abi C D P) {d : Nat} :
    ∀ l : List (Place O.Reg × Place O.Reg), (l.flatMap (RO.emitW d)).length ≤ l.length
  | [] => by simp
  | p :: l => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hL.emitW_length (d := d) l
    have : (RO.emitW d p).length ≤ 1 := by
      rcases p with ⟨d' | o, r | o'⟩
      · exact hL.len_mv d' r
      · simp [emitW]
      · rcases o with x | w
        · exact hL.len_stR d x r
        · simp [emitW]
      · rcases o with x | w <;> simp [emitW]
    omega

/-- The instructions of moves after a call that write `ResDst` places from storable registers
are straight-line. -/
theorem Laws.straight_emitW (hL : RO.Laws abi C D P) (hE : O.ExtLaws abi C D cnt')
    (oracle : Oracle) {d F : Nat} {l : List (Place O.Reg × Place O.Reg)}
    (hdst : ∀ p ∈ l, RO.ResDst C d F p.1 ∧ ∃ r, p.2 = .inl r ∧ O.stOk r) :
    ∀ i ∈ l.flatMap (RO.emitW d), StraightC C abi oracle i := by
  intro i hi
  obtain ⟨p, hp, hi⟩ := List.mem_flatMap.1 hi
  obtain ⟨hd, r, hr, hrs⟩ := hdst p hp
  obtain ⟨p1, p2⟩ := p
  simp only at hr hd
  subst hr
  rcases p1 with d' | o
  · exact hE.straight_mv oracle d' r hd.1 i hi
  · rcases o with x | w
    · exact hL.straight_stR oracle d x r hrs i hi
    · simp [emitW] at hi

/-- `retW d n` moves the `n` result registers into the locations from `d` on of the caller's
frame at word `jc`, as one parallel move: a copy into a register location, a store into a slot.
It keeps every other location and every other word. -/
theorem Laws.run_retW (hL : RO.Laws abi C D P) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} {jc d n : Nat} {fa : Lin.Fn}
    (hfa : fa ∈ P.funs) (hok : D.fnOk fa = true) (hN : jc + frameW C.k C.c fa.frame ≤ N)
    (hdn : d + n ≤ fa.frame) (hn : n ≤ RO.maxRet) {rw : List A.isa.Instr}
    (hrw : RO.retW C.k C.c d n = some rw) {t : MState A.isa.Regs} (hR : Region t.mem lo N)
    (hsp : A.isa.sp t.regs = wa lo jc) {a : UInt64} (hokc : C.ok a lo jc) (hh : t.world.halted = false) (hOk : O.Ok t) :
    ∃ t', runIs abi oracle rw t = some t' ∧ (∀ i ∈ rw, StraightC C abi oracle i) ∧
      rw.length ≤ (RO.resPre d).length + CallOps.resFuel n ∧ Stored lo N t t' ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧
      (∀ x, C.k + C.c ≤ x → d ≤ x → x < d + n →
        word t'.mem lo (jc + x - C.slotB) = O.get t.regs (RO.resR (x - d))) ∧
      (∀ q, q < N → (∀ x, C.k + C.c ≤ x → d ≤ x → x < d + n → q ≠ jc + x - C.slotB) →
        word t'.mem lo q = word t.mem lo q) ∧
      ∀ x, x < C.k + C.c → O.get t'.regs (O.preg x) =
        if d ≤ x ∧ x < d + n then O.get t.regs (RO.resR (x - d)) else O.get t.regs (O.preg x) := by
  simp only [retW, Option.map_eq_some_iff] at hrw
  obtain ⟨l, hseq, rfl⟩ := hrw
  obtain ⟨t₀, h0, m0, w0, sp0, ok0, hB0, hres0, hpr0⟩ := hL.run_resPre (oracle := oracle) (d := d) hfa hok hsp hokc
    hN hR hh hOk
  have hmem : ∀ {p : Place O.Reg × Place O.Reg},
      p ∈ Sel.resMoves RO.resR (O.place (C.k + C.c)) d 0 n ↔ ∃ i, i < n ∧
        p = (O.place (C.k + C.c) (.slot (d + 0 + i)), .inl (RO.resR (0 + i))) :=
    Sel.mem_resMoves 0 n
  have hpl : ∀ x, O.place (C.k + C.c) (.slot x) =
      if x < C.k + C.c then .inl (O.preg x) else .inr (.slot x) := fun _ => rfl
  have hinj : ∀ x y, x < C.k + C.c → y < C.k + C.c → O.preg x = O.preg y → x = y :=
    fun x y hx hy e => hO.preg_inj x y hx hy e
  have hnd : ((Sel.resMoves RO.resR (O.place (C.k + C.c)) d 0 n).map (·.1)).Nodup :=
    Sel.resMoves_nodup 0 n fun a b _ _ _ _ he => by have := place_slot_inj hinj he; omega
  have ht : ∀ p ∈ Sel.resMoves RO.resR (O.place (C.k + C.c)) d 0 n, p.1 ≠ .inl RO.tmpR :=
    fun p hp e => by
      obtain ⟨i, hi, rfl⟩ := hmem.1 hp
      simp only [hpl] at e
      split at e
      · exact hL.tmpR_ne _ ‹_› (Sum.inl.inj e)
      · cases e
  have hdst := hL.resMoves_dst hO hseq hdn hn
  obtain ⟨t', h1, hS1, sp1, ok1, -, hq1, hv1⟩ := hL.run_emitW hE hfa hok hN l t₀ hdst hB0
    (m0 ▸ hR) (sp0.trans hsp) (w0 ▸ hh) ok0
  have par : ∀ p, ResOk C.slotB N jc p → p ≠ .inl RO.tmpR → resView O C.slotB lo jc t' p =
      PMove.par (resView O C.slotB lo jc t₀) (Sel.resMoves RO.resR (O.place (C.k + C.c)) d 0 n) p :=
    fun p hp hpt => by rw [hv1 p hp, PMove.seq_run _ hnd ht hseq _ _ hpt]
  have into : ∀ x, d ≤ x → x < d + n → (O.place (C.k + C.c) (.slot x),
      (.inl (RO.resR (x - d)) : Place O.Reg)) ∈ Sel.resMoves RO.resR (O.place (C.k + C.c)) d 0 n :=
    fun x h1 h2 => hmem.2 ⟨x - d, by omega, by simp [show d + (x - d) = x by omega]⟩
  refine ⟨t', by rw [runIs_append, h0, Option.bind_some, h1],
    List.forall_mem_append.2 ⟨hL.straight_resPre oracle d, hL.straight_emitW hE oracle hdst⟩, ?_,
    (Stored.of_eq hR m0 w0).trans hS1, sp1.trans sp0, fun x hx1 hx2 hx3 => ?_,
    fun q hq hne => ?_, fun x hx => ?_⟩
  · rw [List.length_append]
    have := hL.emitW_length (d := d) l
    have := PMove.seq_length _ hseq
    omega
  · have hxF : jc + x - C.slotB < N := by
      have := slot_lt_frameW (k := C.k) (c := C.c) (show x < fa.frame by omega) hx1
      have := C.c_le_slotB; have := C.slotB_le; omega
    have e := par (.inr (.slot x)) ⟨by have := C.slotB_le; omega, hxF⟩ (by simp)
    rw [PMove.par_of_mem hnd _ (by
      have := into x hx2 hx3; rwa [hpl, ite_eq_right (by omega)] at this)] at e
    exact e.trans (hres0 _ (by omega))
  · rw [hq1 q hq fun x s hs he => ?_, m0]
    rcases PMove.seq_dst _ hseq _ hs with h | ⟨p, hp, hpe⟩
    · cases h
    · obtain ⟨i, hi, rfl⟩ := hmem.1 hp
      simp only [hpl] at hpe
      split at hpe
      · cases hpe
      · cases hpe; exact hne (d + 0 + i) (by omega) (by omega) (by omega) he
  · have e := par (.inl (O.preg x)) trivial (fun h => hL.tmpR_ne x hx (Sum.inl.inj h))
    simp only [resView] at e
    rw [e]
    by_cases hd' : d ≤ x ∧ x < d + n
    · rw [ite_eq_left hd', PMove.par_of_mem hnd _ (by
        have := into x hd'.1 hd'.2; rwa [hpl, ite_eq_left hx] at this)]
      exact hres0 _ (by omega)
    · rw [ite_eq_right hd', PMove.par_of_not _ fun s hs => ?_]
      · exact hpr0 x hx
      · obtain ⟨i, hi, he⟩ := hmem.1 hs
        simp only [Prod.mk.injEq, hpl] at he
        obtain ⟨he, -⟩ := he
        split at he
        · exact hd' (by have := hinj _ _ hx ‹_› (Sum.inl.inj he); omega)
        · cases he

variable (RO C) in
/-- Proof-only evidence: what the caller's result moves `retW d n` leave in `m₄`, run from `m₃`
in the caller's frame at word `jc`. It restates the last three facts `Laws.run_retW` gives. -/
structure RetMoved (lo N jc d n : Nat) (m₃ m₄ : MState A.isa.Regs) : Prop where
  /-- A result slot location holds its result register's value. -/
  slot : ∀ x, C.k + C.c ≤ x → d ≤ x → x < d + n →
    word m₄.mem lo (jc + x - C.slotB) = O.get m₃.regs (RO.resR (x - d))
  /-- Every other word of the stack region is kept. -/
  words : ∀ q, q < N → (∀ x, C.k + C.c ≤ x → d ≤ x → x < d + n → q ≠ jc + x - C.slotB) →
    word m₄.mem lo q = word m₃.mem lo q
  /-- A result register location holds its result, and every other location register is kept. -/
  regs : ∀ x, x < C.k + C.c → O.get m₄.regs (O.preg x) =
    if d ≤ x ∧ x < d + n then O.get m₃.regs (RO.resR (x - d)) else O.get m₃.regs (O.preg x)

/-- After a return and the caller's result moves, every caller location that the call defines
or does not kill holds the caller's frame with the results written from `act.dst` on. A result
location holds its result; any other location is a register below `k`, which holds what the
caller saw, or a word of the caller's frame, which nothing wrote. -/
theorem ret_locs (hO : O.Laws abi C D cnt') {j g : Nat}
    {fn fa : Lin.Fn} (hfn : P.funs[g]? = some fn) {args : List Operand} {act : Lin.Act}
    {fr : Flat.Frame} {m m₃ m₄ : MState A.isa.Regs} {rv₀ : RegView}
    (hroomc : j + C.next fn + C.fw fa ≤ N)
    (hkill : ∀ x, C.k ≤ x → x < C.k + C.c → C.kill (.call g args act.dst) x = true)
    (hCL : LocsOk lo C.k C.c C.slotB rv₀ m.mem (j + C.next fn) fa.frame act.frame)
    (hres : ∀ i, i < fn.ret.length →
      O.get m₃.regs (RO.resR i) = (List.map (Operand.eval fr) fn.ret).getD i 0)
    (hcv : ∀ x, x < C.k → O.get m₃.regs (O.preg x) = rv₀ x) (hmem : m₃.mem = m.mem)
    (hR : RetMoved RO C lo N (j + C.next fn) act.dst fn.ret.length m₃ m₄) :
    ∀ y, y < fa.frame → (C.kill (.call g args act.dst) y = false ∨
      RegAlloc.Live.defs P (.call g args act.dst) y = true) →
      locVal C lo m₄ (j + C.next fn) y =
        Flat.Frame.writes act.frame act.dst (fn.ret.map (Operand.eval fr)) y := by
  intro y hy hky
  have hcl := hCL y hy
  simp only [locVal]
  rw [writes_apply]
  simp only [List.length_map]
  by_cases hyc : y < C.k + C.c
  · rw [ite_eq_left hyc, hO.reg_get _ _ hyc, hR.regs y hyc]
    rw [ite_eq_left hyc] at hcl
    by_cases hd : act.dst ≤ y ∧ y < act.dst + fn.ret.length
    · rw [ite_eq_left hd, ite_eq_left hd, hres _ (by omega)]
    · rw [ite_eq_right hd, ite_eq_right hd]
      have hyk : y < C.k := by
        rcases hky with h | h
        · refine Nat.lt_of_not_le fun hky => ?_
          rw [hkill y hky hyc] at h
          cases h
        · simp [RegAlloc.Live.defs, RegAlloc.retLen, hfn] at h; omega
      rw [hcv y hyk, hcl]
  · rw [ite_eq_right hyc]
    rw [ite_eq_right hyc] at hcl
    have hyN : j + C.next fn + y - C.slotB < N := by
      have := C.slot_word fa y hy (by omega); have := C.off_data fa; omega
    have := C.slotB_le
    by_cases hd : act.dst ≤ y ∧ y < act.dst + fn.ret.length
    · rw [ite_eq_left hd, hR.slot y (by omega) hd.1 hd.2, hres _ (by omega)]
    · rw [ite_eq_right hd, hR.words _ hyN fun x h1 h2 h3 e => hd ⟨by omega, by omega⟩, hmem, hcl]

end ResOps

namespace CallOps

variable {O : Ops A} {CO : CallOps A O} {abi : Abi A.isa} {C : Conv A} {D : Selector A}
  {P : Lin.Prog} {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat}
  {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat}
  {AP : Asm.Prog A} {symTab : String → Option UInt64} {lo N : Nat}

/-- The result-move laws of `CO`. -/
theorem Laws.res (hL : CO.Laws abi C D P cnt) : CO.res.Laws abi C D P :=
  { tmpR_ld := hL.tmpR_ld, tmpR_st := hL.tmpR_st, tmpR_ne := hL.tmpR_ne, resR_ld := hL.resR_ld,
    resR_st := hL.resR_st, resR_inj := hL.resR_inj, resR_tmp := hL.resR_tmp,
    resR_ne := hL.resR_ne, straight_resPre := hL.straight_resPre,
    straight_stR := hL.straight_stR, len_mv := hL.len_mv, len_stR := hL.len_stR,
    rbase_keep := hL.rbase_keep, run_resPre := hL.run_resPre, run_stR := hL.run_stR }

/-- The return block of `fn` loads the returned words, restores the location registers below
`min k F` and runs the tail. Run from a related state, it reaches the return address in word
`j + frameW F`, when a state at that address satisfies `Ok`, with the stack pointer at the
caller's frame word `j + next F`. The returned words
are in the result registers, the location registers below `k` hold what the caller sees, and
memory, the world and the convention's register invariant are kept. -/
theorem Laws.run_retBlock (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true)
    (hbelow : Lin.OpsBelow fn.ret fn.frame) {rl : List A.isa.Instr}
    (hrl : CO.retLd C.k C.c fn.ret = some rl) (hjN : j + C.next fn ≤ N)
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
      ((rl ++ CO.restores 0 (min C.k fn.frame) ++ CO.tail (C.lra fn) (frameW C.k C.c fn.frame)).map O.op))
    (hraOk : ∀ t : MState A.isa.Regs,
      A.isa.pc t.regs = (if C.lra fn then C.ra m.regs else word m.mem lo (j + frameW C.k C.c fn.frame)) →
        O.Ok t)
    (cy : Nat) :
    ∃ t, Leg abi oracle (SpFrom lo N j) m cy ((rl ++ CO.restores 0 (min C.k fn.frame)).length +
        (CO.tail (C.lra fn) (frameW C.k C.c fn.frame)).length) t ∧
      A.isa.pc t.regs = (if C.lra fn then C.ra m.regs else word m.mem lo (j + frameW C.k C.c fn.frame)) ∧
      A.isa.sp t.regs = wa lo (j + C.next fn) ∧ t.mem = m.mem ∧ t.world = m.world ∧
      (∀ i, i < fn.ret.length →
        O.get t.regs (CO.resR i) = (fn.ret.map (Operand.eval s.frame)).getD i 0) ∧
      (∀ x, x < C.k →
        O.get t.regs (O.preg x) = callerView lo (C.saves P s.fn) m.mem (j + C.saveB fn) (C.reg m.regs) x) ∧
      C.regOk symTab t.regs := by
  have hret := hL.fnOk_ret fn hok
  have hgt := hL.fw_lt_next fn; rw [hL.fw_eq] at hgt
  have hmF : min C.k fn.frame ≤ frameW C.k C.c fn.frame := by unfold frameW; omega
  obtain ⟨t1, h1, hs1, hm1, hw1, hsp1, ok1, hk1, hv1⟩ := hL.run_retLd hO hE hM hok hbelow hrl
  obtain ⟨t2, h2, hm2, hw2, hsp2, ok2, hv2, hk2⟩ := hL.run_restores hO hok (j := j) hM.ok
    (min C.k fn.frame) 0 t1 (hm1 ▸ hM.region) (hsp1.trans hM.sp) (hw1 ▸ hM.halted) ok1
    (by omega) (by omega)
  have hs : ∀ i ∈ rl ++ CO.restores 0 (min C.k fn.frame), StraightC C abi oracle i :=
    List.forall_mem_append.2 ⟨hs1, hL.straight_restores hO oracle 0 _ (by omega)⟩
  have hrun : runIs abi oracle (rl ++ CO.restores 0 (min C.k fn.frame)) m = some t2 := by
    rw [runIs_append, h1, Option.bind_some, h2]
  rw [List.map_append] at hcode
  obtain ⟨hc₁, hc₂⟩ := seqAt_append hl hcode
  obtain ⟨hrunA, hFA, hpcA, hallA⟩ := Ops.run_ops (oracle := oracle) hO hl hil cy hc₁ hM.rip hM.wx hs hrun
  obtain ⟨ins, code, hr, he, hcd⟩ := hc₂
  rw [hO.resolveAt_op] at hr
  cases hr
  have hm₂ : t2.mem = m.mem := hm2.trans hm1
  obtain ⟨t, L₃, hpc₃, hsp₃, hm₃, hw₃, hres₃, hpreg₃, hB₃⟩ := hL.run_tail (oracle := oracle)
    (cy := cy + (rl ++ CO.restores 0 (min C.k fn.frame)).length)
    (ra := if C.lra fn then C.ra m.regs else word m.mem lo (j + frameW C.k C.c fn.frame)) hok
    (hsp2.trans (hsp1.trans hM.sp)) hM.ok hjN (by rw [hm₂, runIs_ra hs hrun]) he (by rw [hpcA, hm₂]; exact hcd) (hm₂ ▸ hM.wx) (hm₂ ▸ hM.region)
    (by rw [hw2, hw1]; exact hM.halted) ok2 hraOk
  refine ⟨t, Leg.trans (Leg.of_run hrunA (hallA.mono fun x hx => ⟨j, Nat.le_refl _, by omega, hx.trans hM.sp⟩))
    L₃, hpc₃, hsp₃, hm₃.trans hm₂, by rw [hw₃, hw2, hw1], fun i hi => ?_,
    fun x hx => ?_, hB₃ symTab (runIs_regOk hs hrun hM.regOk)⟩
  · rw [hres₃ i (by omega), hk2 _ fun l _ => hL.resR_ne i _ (by omega) (by omega)]
    exact hv1 i hi
  · rw [hpreg₃ x hx]
    simp only [callerView, hL.saveB_eq, Nat.add_zero]
    split
    · rename_i hxm
      have hxm := C.saves_lt _ _ _ hxm; rw [calleeFrame_eq hM.hfn] at hxm
      have := hv2 x hxm
      simp only [Nat.zero_add, Nat.add_zero] at this
      rw [this, hm1]
    · rename_i hxm
      have hxm : ¬ x < min C.k fn.frame := fun h =>
        hxm (hL.full P s.fn x (by omega) (by rw [calleeFrame_eq hM.hfn]; omega))
      rw [hk2 _ fun l hl e => by have := hO.preg_inj _ _ (by omega) (by omega) e; omega,
        hk1 _ (fun q _ e => hL.resR_ne q x (by omega) hx e.symm) (hL.tmpR_ne x (by omega)),
        hO.reg_get _ _ (by omega)]

end CallOps

end Millipede.Sel
