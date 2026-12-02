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

From the laws, this module proves once for every ISA that a call block followed by the callee's
entry re-establishes the relation with the callee's activation (`CallOps.Laws.sim_call`), and that
a return block followed by the caller's moves of the returned words re-establishes it with the
caller's activation, up to the caller-saved locations the call destroys (`CallOps.Laws.sim_ret`).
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
  /-- The selector accepts only functions without a data block. -/
  fnOk_data : ∀ fn, D.fnOk fn = true → fn.data = 0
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
        if q = jc + x - C.c then O.get t.regs r else word t.mem lo q) ∧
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
        if q = jc + x - C.c then O.get t.regs r else word t.mem lo q) ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ RO.RBase lo jc d t'.regs ∧
      ∀ r', O.get t'.regs r' = O.get t.regs r'

namespace CallOps

variable {O : Ops A} {CO : CallOps A O} {abi : Abi A.isa} {C : Conv A} {D : Selector A}
  {P : Lin.Prog} {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat}
  {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat}
  {AP : Asm.Prog A} {symTab : String → Option UInt64} {lo N : Nat}

/-! ## The call sequence -/

/-- The saves store the `n` location registers from `x` on that `keep` names into the callee
frame words from `j' + x` on, and change no other word. -/
theorem Laws.run_saves (hL : CO.Laws abi C D P cnt) {oracle : Oracle} {j' W : Nat} (keep : Nat → Bool)
    (hjN : j' + W < N) : ∀ (n x : Nat) (t : MState A.isa.Regs), CO.CBase lo j' W t.regs →
    Region t.mem lo N → t.world.halted = false → O.Ok t → x + n ≤ W → x + n ≤ C.k →
    ∃ t', runIs abi oracle (CO.saves W keep x n) t = some t' ∧ Stored lo N t t' ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ CO.CBase lo j' W t'.regs ∧
      (∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)) ∧
      (∀ q, q < N → (q < j' + x ∨ j' + x + n ≤ q) → word t'.mem lo q = word t.mem lo q) ∧
      ∀ y, x ≤ y → y < x + n → keep y = true →
        word t'.mem lo (j' + y) = O.get t.regs (O.preg y)
  | 0, _, t, hB, hR, _, hOk, _, _ =>
    ⟨t, rfl, Stored.refl hR, rfl, hOk, hB, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => by omega⟩
  | n + 1, x, t, hB, hR, hh, hOk, hW, hk => by
    have step : ∀ t₁ : MState A.isa.Regs, Stored lo N t t₁ → A.isa.sp t₁.regs = A.isa.sp t.regs →
        O.Ok t₁ → CO.CBase lo j' W t₁.regs →
        (∀ y, y < C.k + C.c → O.get t₁.regs (O.preg y) = O.get t.regs (O.preg y)) →
        (∀ q, q < N → q ≠ j' + x → word t₁.mem lo q = word t.mem lo q) →
        (keep x = true → word t₁.mem lo (j' + x) = O.get t.regs (O.preg x)) →
        runIs abi oracle (CO.saves W keep x (n + 1)) t =
          (runIs abi oracle (if keep x then CO.stC W x (O.preg x) else []) t).bind
            (runIs abi oracle (CO.saves W keep (x + 1) n)) →
        runIs abi oracle (if keep x then CO.stC W x (O.preg x) else []) t = some t₁ →
        ∃ t', runIs abi oracle (CO.saves W keep x (n + 1)) t = some t' ∧ Stored lo N t t' ∧
          A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ CO.CBase lo j' W t'.regs ∧
          (∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)) ∧
          (∀ q, q < N → (q < j' + x ∨ j' + x + (n + 1) ≤ q) → word t'.mem lo q = word t.mem lo q) ∧
          ∀ y, x ≤ y → y < x + (n + 1) → keep y = true →
            word t'.mem lo (j' + y) = O.get t.regs (O.preg y) := by
      intro t₁ hS hsp hOk1 hB1 hr1 hq1 hv1 hrun h1
      obtain ⟨t', h2, hS2, hsp2, hOk2, hB2, hr2, hq2, hv2⟩ :=
        Laws.run_saves hL keep hjN n (x + 1) t₁ hB1 hS.region (hS.world ▸ hh) hOk1 (by omega)
          (by omega)
      refine ⟨t', by rw [hrun, h1, Option.bind_some, h2], hS.trans hS2, hsp2.trans hsp, hOk2, hB2,
        fun y hy => (hr2 y hy).trans (hr1 y hy), fun q hq hq' => ?_, fun y hy1 hy2 hky => ?_⟩
      · rw [hq2 q hq (by omega), hq1 q hq (by omega)]
      · by_cases hyx : y = x
        · subst hyx; rw [hq2 _ (by omega) (by omega)]; exact hv1 hky
        · rw [hv2 y (by omega) (by omega) hky, hr1 y (by omega)]
    have hrun : runIs abi oracle (CO.saves W keep x (n + 1)) t =
        (runIs abi oracle (if keep x then CO.stC W x (O.preg x) else []) t).bind
          (runIs abi oracle (CO.saves W keep (x + 1) n)) := by
      rw [saves, runIs_append]
    cases hkx : keep x
    · exact step t (Stored.refl hR) rfl hOk hB (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun h => absurd h (by simp [hkx])) hrun (by simp [hkx])
    · obtain ⟨t₁, h1, hw1, hF1, hl1, hR1, hq1, hsp1, hOk1, hB1, hr1⟩ :=
        hL.run_stC (oracle := oracle) (x := x) (r := O.preg x) hB (show x < W by omega) hjN hR hh hOk
          (hL.preg_st x (show x < C.k by omega))
      exact step t₁ ⟨hw1, hF1, hl1, hR1⟩ hsp1 hOk1 hB1 hr1
        (fun q hq hne => by rw [hq1 q hq]; simp [hne]) (fun _ => by rw [hq1 _ (by omega)]; simp)
        hrun (by simpa [hkx] using h1)

/-- `argMems` stores the operands `os` whose locations from `l` on `ent` names into the callee
frame words of those locations. It runs while the caller's location registers are in place and
keeps them, the words from `j` on and every other word. -/
theorem Laws.run_argMems (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt') {oracle : Oracle} {s : Lin.State}
    {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {j' W : Nat}
    (hjW : j' + W < j) (ent : Nat → Bool) :
    ∀ (os : List Operand) (l : Nat) (t : MState A.isa.Regs), CO.CBase lo j' W t.regs →
    Region t.mem lo N → (∀ i, j ≤ i → i < N → word t.mem lo i = word m.mem lo i) →
    A.isa.sp t.regs = A.isa.sp m.regs → t.world.halted = false → O.Ok t →
    O.Keeps (C.k + C.c) m.regs t.regs → Lin.OpsBelow os fn.frame → l + os.length ≤ W + C.c →
    (os = [] ∨ C.k + C.c ≤ l) →
    ∃ t', runIs abi oracle (CO.argMems C.c W ent l os) t = some t' ∧ Stored lo N t t' ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ CO.CBase lo j' W t'.regs ∧
      O.Keeps (C.k + C.c) t.regs t'.regs ∧
      (∀ q, q < N → (q < j' + (l - C.c) ∨ j' + (l - C.c) + os.length ≤ q) →
        word t'.mem lo q = word t.mem lo q) ∧
      ∀ i, i < os.length → ent (l + i) = true →
        word t'.mem lo (j' + (l + i - C.c)) = (os.map (Operand.eval s.frame)).getD i 0
  | [], _, t, hB, hR, _, _, _, hOk, _, _, _, _ =>
    ⟨t, rfl, Stored.refl hR, rfl, hOk, hB, fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => by simp at h⟩
  | o :: os, l, t, hB, hR, hw, hsp, hh, hOk, hK, ho, hl, hl0 => by
    simp only [List.length_cons] at hl
    have hkl : C.k + C.c ≤ l := hl0.resolve_left (by simp)
    have hjN := (matchAt_room hM).1
    have ho' : Lin.OpsBelow os fn.frame := fun y hy => ho y (by simp at hy ⊢; exact Or.inr hy)
    -- the rest from `l + 1`, after a state `t₁` that the first operand's code reached
    have rest : ∀ t₁ : MState A.isa.Regs, Stored lo N t t₁ → A.isa.sp t₁.regs = A.isa.sp t.regs →
        O.Ok t₁ → CO.CBase lo j' W t₁.regs → O.Keeps (C.k + C.c) t.regs t₁.regs →
        (∀ q, q < N → q ≠ j' + (l - C.c) → word t₁.mem lo q = word t.mem lo q) →
        (ent l = true → word t₁.mem lo (j' + (l - C.c)) = o.eval s.frame) →
        runIs abi oracle (if ent l then CO.argMem C.c W l o else []) t = some t₁ →
        ∃ t', runIs abi oracle (CO.argMems C.c W ent l (o :: os)) t = some t' ∧ Stored lo N t t' ∧
          A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ CO.CBase lo j' W t'.regs ∧
          O.Keeps (C.k + C.c) t.regs t'.regs ∧
          (∀ q, q < N → (q < j' + (l - C.c) ∨ j' + (l - C.c) + (o :: os).length ≤ q) →
            word t'.mem lo q = word t.mem lo q) ∧
          ∀ i, i < (o :: os).length → ent (l + i) = true →
            word t'.mem lo (j' + (l + i - C.c)) = ((o :: os).map (Operand.eval s.frame)).getD i 0 := by
      intro t₁ hS hsp1 hOk1 hB1 hK1 hq1 hv1 h1
      obtain ⟨t', h2, hS2, hsp2, hOk2, hB2, hK2, hq2, hv2⟩ :=
        Laws.run_argMems hL hO hM hok hjW ent os (l + 1) t₁ hB1 hS.region
          (fun i h h' => (hq1 i h' (by omega)).trans (hw i h h')) (hsp1.trans hsp)
          (hS.world ▸ hh) hOk1 (fun x hx => (hK1 x hx).trans (hK x hx)) ho' (by omega)
          (Or.inr (by omega))
      refine ⟨t', by rw [argMems, runIs_append, h1, Option.bind_some, h2], hS.trans hS2,
        hsp2.trans hsp1, hOk2, hB2, fun x hx => (hK2 x hx).trans (hK1 x hx), fun q hq hq' => ?_,
        fun i hi hei => ?_⟩
      · simp only [List.length_cons] at hq'
        rw [hq2 q hq (by omega), hq1 q hq (by omega)]
      · cases i with
        | zero =>
          simp only [Nat.add_zero] at hei
          rw [hq2 _ (by omega) (by omega)]; simpa using hv1 hei
        | succ i =>
          have := hv2 i (by simp at hi; omega) (by rw [← hei]; congr 1; omega)
          rw [show l + 1 + i = l + (i + 1) by omega] at this; simpa using this
    cases he : ent l
    · exact rest t (Stored.refl hR) rfl hOk hB (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun h => absurd h (by simp [he])) (by simp [he])
    obtain ⟨t₀, h0, hm0, hw0, hsp0, hOk0, hv0, hk0⟩ :=
      hL.run_srcA (oracle := oracle) (o := o) hM hok (fun y hy => ho y (by simp at hy ⊢; exact Or.inl hy))
        hR hw hsp hh hOk (hK.op o)
    have hB0 : CO.CBase lo j' W t₀.regs :=
      hL.cbase_keep hB hsp0 fun r hr => hk0 r fun e => hL.cb_r0 (e ▸ hr)
    obtain ⟨t₁, h1, hw1, hF1, hl1, hR1, hq1, hsp1, hOk1, hB1, hr1⟩ :=
      hL.run_stC (oracle := oracle) (x := l - C.c) (r := (CO.srcA o).2) hB0 (by omega) (by omega)
        (hm0 ▸ hR) (hw0 ▸ hh) hOk0 (hL.srcA_st o)
    have hK0 : O.Keeps (C.k + C.c) t.regs t₀.regs := fun x hx => hk0 _ (hO.ne_r0 x hx)
    exact rest t₁ (Stored.trans (Stored.of_eq hR hm0 hw0) ⟨hw1, hF1, hl1, hR1⟩)
      (hsp1.trans hsp0) hOk1 hB1 (fun x hx => (hr1 x hx).trans (hK0 x hx))
      (fun q hq hne => by rw [hq1 q hq, ite_eq_right hne, hm0])
      (fun _ => by rw [hq1 _ (by omega), ite_eq_left rfl, hv0])
      (by simp only [he, ite_true, argMem]; rw [runIs_append, h0, Option.bind_some, h1])

variable (CO C) in
/-- What loading the register arguments needs of a state `t` of the call block, where `m` is the
related state at the call and the callee frame of `W` words is at word `j'`. Its memory is `mem`,
whose words `j' + y` for `y < g` hold the saved location registers of `m` that `keep` names and
whose words from `j` on are `m`'s. It has `m`'s stack pointer, the callee frame is addressable,
and its preserved location registers from `l` on are still `m`'s. -/
structure ArgSt (lo N j j' W g l : Nat) (keep : Nat → Bool) (m : MState A.isa.Regs) (mem : Memory)
    (t : MState A.isa.Regs) : Prop where
  hmem : t.mem = mem
  region : Region mem lo N
  sp : A.isa.sp t.regs = A.isa.sp m.regs
  halted : t.world.halted = false
  ok : O.Ok t
  cbase : CO.CBase lo j' W t.regs
  saves : ∀ y, y < g → keep y = true → word mem lo (j' + y) = O.get m.regs (O.preg y)
  slots : ∀ i, j ≤ i → i < N → word mem lo i = word m.mem lo i
  regs : ∀ x, x < C.k → l ≤ x → O.get t.regs (O.preg x) = O.get m.regs (O.preg x)

/-- An `ArgSt` state after a run that keeps memory, the world, the stack pointer, the registers
`CBase` reads and the preserved location registers from `l'` on. -/
theorem Laws.argSt_next (hL : CO.Laws abi C D P cnt) {j j' W g l l' : Nat} {keep : Nat → Bool}
    {m : MState A.isa.Regs} {mem : Memory} {t t' : MState A.isa.Regs}
    (hS : ArgSt CO C lo N j j' W g l keep m mem t) (hm : t'.mem = t.mem) (hw : t'.world = t.world)
    (hsp : A.isa.sp t'.regs = A.isa.sp t.regs) (hOk : O.Ok t')
    (hcb : ∀ r ∈ CO.cbRegs, O.get t'.regs r = O.get t.regs r) (hl : l ≤ l')
    (hr : ∀ x, x < C.k → l' ≤ x → O.get t'.regs (O.preg x) = O.get t.regs (O.preg x)) :
    ArgSt CO C lo N j j' W g l' keep m mem t' :=
  ⟨hm.trans hS.hmem, hS.region, hsp.trans hS.sp, by rw [hw]; exact hS.halted, hOk,
    hL.cbase_keep hS.cbase hsp hcb, hS.saves, hS.slots,
    fun x hx hlx => (hr x hx hlx).trans (hS.regs x hx (by omega))⟩

/-- `argReg W n x o` sets the register of location `x`, the next preserved location `n` or a
caller-saved one, to the operand's value. It reads the value from the caller's slot, from a
register not yet overwritten, or from the save word of a preserved one that was. -/
theorem Laws.run_argReg (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {j' W g n x : Nat}
    {keep : Nat → Bool} {mem : Memory} {t : MState A.isa.Regs}
    (hS : ArgSt CO C lo N j j' W g n keep m mem t) (hjW : j' + W < j) (hgW : g ≤ W) (hn : n ≤ g)
    (hx : x < C.k + C.c) (hxn : x < C.k → x = n ∧ n < g) {o : Operand}
    (ho : Lin.OpsBelow [o] fn.frame) (hko : ∀ y, o = .slot y → keep y = true)
    (hC : ∀ y, o = .slot y → C.k ≤ y → y < C.k + C.c →
      O.get t.regs (O.preg y) = O.get m.regs (O.preg y)) :
    ∃ t', runIs abi oracle (CO.argReg C.k C.c W n x o) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      O.get t'.regs (O.preg x) = o.eval s.frame ∧
      ∀ r, r ≠ O.preg x → O.get t'.regs r = O.get t.regs r := by
  have hjN := (matchAt_room hM).1
  have hd := hO.ld_preg x hx
  cases o with
  | imm w =>
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := hL.run_ldI (oracle := oracle) (w := w) hd hS.halted hS.ok
    exact ⟨t', h1, h2, h3, h4, h5, h6, h7⟩
  | slot y =>
    have hy : y < fn.frame := ho y List.mem_cons_self
    have hmv : O.get t.regs (O.preg y) = s.frame y → ∃ t', runIs abi oracle (O.mv (O.preg x) (O.preg y)) t =
        some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧ A.isa.sp t'.regs = A.isa.sp t.regs ∧
        O.Ok t' ∧ O.get t'.regs (O.preg x) = (Operand.slot y).eval s.frame ∧
        ∀ r, r ≠ O.preg x → O.get t'.regs r = O.get t.regs r := fun hv => by
      obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := hE.run_mv (oracle := oracle) (r := O.preg y) hd hS.halted hS.ok
      exact ⟨t', h1, h2, h3, h4, h5, h6.trans hv, h7⟩
    by_cases hyk : y < C.k
    · have hv := hO.get_preg hM (show y < C.k + C.c by omega) hy
      by_cases hyn : y < n
      · obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := hL.run_ldC (oracle := oracle) (x := y) (r := O.preg x)
          hS.cbase (by omega) (by omega) (hS.hmem ▸ hS.region) hS.halted hS.ok hd
        refine ⟨t', by simpa [argReg, hyk, hyn] using h1, h2, h3, h4, h5, ?_, h7⟩
        rw [h6, hS.hmem, hS.saves y (by omega) (hko y rfl), hv]; rfl
      · have hk := hS.regs y hyk (by omega)
        by_cases hyx : y = x
        · subst hyx
          exact ⟨t, by simp [argReg, hyk, hyn], rfl, rfl, rfl, hS.ok, hk.trans hv,
            fun _ _ => rfl⟩
        · simpa [argReg, hyk, hyn, hyx] using hmv (hk.trans hv)
    · by_cases hyc : y < C.k + C.c
      · simpa [argReg, hyk, hyc] using
          hmv ((hC y rfl (by omega) hyc).trans (hO.get_preg hM hyc hy))
      · have hyW := slot_lt_frameW (k := C.k) (c := C.c) hy (by omega)
        have hroom := hM.room; rw [hL.fw_eq] at hroom
        obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := hL.run_ldF (oracle := oracle) (x := y - C.c)
          (r := O.preg x) hok (by omega) (hS.sp.trans hM.sp) hM.ok (by omega) (hS.hmem ▸ hS.region)
          hS.halted hS.ok hd
        refine ⟨t', by simpa [argReg, hyk, hyc] using h1, h2, h3, h4, h5, ?_, h7⟩
        have hl := hM.locs y hy
        rw [ite_eq_right hyc] at hl
        rw [h6, hS.hmem, hS.slots _ (by omega) (by omega), show j + (y - C.c) = j + y - C.c by omega,
          hl]; rfl

/-- `argRegs` sets the register of location `l + i` to operand `i` of `os` when `ent` names
`l + i`, for preserved locations below `g`. It writes no memory and keeps the other location
registers and every register of no location. -/
theorem Laws.run_argRegs (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {j' W g : Nat}
    {keep : Nat → Bool} {mem : Memory} (hjW : j' + W < j) (hg : g ≤ C.k) (hgW : g ≤ W)
    (ent : Nat → Bool) :
    ∀ (os : List Operand) (l : Nat) (t : MState A.isa.Regs), ArgSt CO C lo N j j' W g l keep m mem t →
    Lin.OpsBelow os fn.frame → l + os.length ≤ g → (∀ y, Operand.slot y ∈ os → keep y = true) →
    (∀ y, C.k ≤ y → y < C.k + C.c → O.get t.regs (O.preg y) = O.get m.regs (O.preg y)) →
    ∃ t', runIs abi oracle (CO.argRegs C.k C.c W ent l os) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      (∀ i, i < os.length → ent (l + i) = true →
        O.get t'.regs (O.preg (l + i)) = (os.map (Operand.eval s.frame)).getD i 0) ∧
      (∀ x, x < C.k + C.c → (x < l ∨ l + os.length ≤ x ∨ ent x = false) →
        O.get t'.regs (O.preg x) = O.get t.regs (O.preg x)) ∧
      ∀ r, (∀ x, x < C.k + C.c → O.preg x ≠ r) → O.get t'.regs r = O.get t.regs r
  | [], _, t, hS, _, _, _, _ => ⟨t, rfl, rfl, rfl, rfl, hS.ok, fun _ h _ => absurd h (by simp),
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | o :: os, l, t, hS, ho, hl, hko, hC => by
    simp only [List.length_cons] at hl
    have ho' : Lin.OpsBelow os fn.frame := fun y hy => ho y (by simp at hy ⊢; exact Or.inr hy)
    have hko' : ∀ y, Operand.slot y ∈ os → keep y = true := fun y hy => hko y (List.mem_cons_of_mem _ hy)
    have hpos : ∀ x, (x < l ∨ l + (os.length + 1) ≤ x ∨ ent x = false) → x ≠ l →
        (x < l + 1 ∨ l + 1 + os.length ≤ x ∨ ent x = false) := fun x h hxl => by
      rcases h with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr h)
    have hval : ∀ (t' : MState A.isa.Regs) (v : UInt64), (∀ i, i < os.length → ent (l + 1 + i) = true →
        O.get t'.regs (O.preg (l + 1 + i)) = (os.map (Operand.eval s.frame)).getD i 0) →
        (ent l = true → O.get t'.regs (O.preg l) = v) → v = o.eval s.frame →
        ∀ i, i < os.length + 1 → ent (l + i) = true →
          O.get t'.regs (O.preg (l + i)) = ((o :: os).map (Operand.eval s.frame)).getD i 0 :=
      fun t' v hv h0 hv0 i hi hei => by
        cases i with
        | zero => rw [Nat.add_zero] at hei ⊢; rw [h0 hei, hv0]; simp
        | succ i =>
          rw [show l + (i + 1) = l + 1 + i by omega] at hei ⊢
          rw [hv i (by omega) hei]; simp
    cases he : ent l
    · obtain ⟨t', r2, m2, w2, sp2, ok2, v2, k2, o2⟩ := Laws.run_argRegs hL hO hE hM hok hjW hg hgW ent
        os (l + 1) t (hL.argSt_next hS rfl rfl rfl hS.ok (fun _ _ => rfl) (by omega) fun _ _ _ => rfl)
        ho' (by omega) hko' hC
      exact ⟨t', by simpa [argRegs, he] using r2, m2, w2, sp2, ok2,
        hval t' (o.eval s.frame) v2 (by simp [he]) rfl,
        fun x hx hlx => k2 x hx (by
          by_cases hxl : x = l
          · subst hxl; exact Or.inr (Or.inr he)
          · exact hpos x hlx hxl),
        o2⟩
    obtain ⟨t1, r1, m1, w1, sp1, ok1, v1, k1⟩ := hL.run_argReg (oracle := oracle) hO hE hM hok hS hjW hgW
      (by omega) (x := l) (by omega) (fun _ => ⟨rfl, by omega⟩) (o := o)
      (fun y hy => ho y (by simp at hy ⊢; exact Or.inl hy))
      (fun y hy => hko y (hy ▸ List.mem_cons_self)) (fun y _ h1 h2 => hC y h1 h2)
    have hne : ∀ x, x < C.k + C.c → x ≠ l → O.preg x ≠ O.preg l := fun x hx hxl e =>
      hxl (hO.preg_inj x l hx (by omega) e)
    have hcb : ∀ r ∈ CO.cbRegs, O.get t1.regs r = O.get t.regs r := fun r hr =>
      k1 r fun e => hL.cb_preg l (by omega) (e ▸ hr)
    obtain ⟨t', r2, m2, w2, sp2, ok2, v2, k2, o2⟩ := Laws.run_argRegs hL hO hE hM hok hjW hg hgW ent
      os (l + 1) t1 (hL.argSt_next hS m1 w1 sp1 ok1 hcb (by omega) fun x hx hlx =>
        k1 _ (hne x (by omega) (by omega))) ho' (by omega) hko'
      (fun y h1 h2 => (k1 _ (hne y h2 (by omega))).trans (hC y h1 h2))
    refine ⟨t', by simp only [argRegs, he, ite_true]; rw [runIs_append, r1, Option.bind_some, r2],
      m2.trans m1, w2.trans w1, sp2.trans sp1, ok2, hval t' (o.eval s.frame) v2
        (fun _ => (k2 _ (by omega) (Or.inl (by omega))).trans v1) rfl,
      fun x hx hlx => ?_, fun r hr => by rw [o2 r hr, k1 r (Ne.symm (hr l (by omega)))]⟩
    have hxl : x ≠ l := by
      rintro rfl; rcases hlx with h | h | h
      · omega
      · simp at h <;> omega
      · simp [he] at h
    rw [k2 x hx (hpos x hlx hxl), k1 _ (hne x hx hxl)]

/-- `cLoads W g ent l os`, after the preserved register arguments, loads each operand `i` that is
in no caller-saved location into the register of location `l + i` when `ent` names it. It writes
no memory and changes no other register. -/
theorem Laws.run_cLoads (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {j' W g : Nat}
    {keep : Nat → Bool} {mem : Memory} (hjW : j' + W < j) (hgW : g ≤ W) (ent : Nat → Bool) :
    ∀ (os : List Operand) (l : Nat) (t : MState A.isa.Regs), ArgSt CO C lo N j j' W g g keep m mem t →
    Lin.OpsBelow os fn.frame → C.k ≤ l → l + os.length ≤ C.k + C.c →
    (∀ y, Operand.slot y ∈ os → keep y = true) →
    ∃ t', runIs abi oracle (CO.cLoads C.k C.c W g ent l os) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      (∀ i, i < os.length → ent (l + i) = true → isC C.k C.c (os[i]?.getD (.imm 0)) = false →
        O.get t'.regs (O.preg (l + i)) = (os[i]?.getD (.imm 0)).eval s.frame) ∧
      ∀ r, (∀ i, i < os.length → ent (l + i) = true →
        isC C.k C.c (os[i]?.getD (.imm 0)) = false → O.preg (l + i) ≠ r) →
        O.get t'.regs r = O.get t.regs r
  | [], _, t, hS, _, _, _, _ => ⟨t, rfl, rfl, rfl, rfl, hS.ok, fun _ h => absurd h (by simp),
      fun _ _ => rfl⟩
  | o :: os, l, t, hS, ho, hkl, hl, hko => by
    simp only [List.length_cons] at hl
    have ho' : Lin.OpsBelow os fn.frame := fun y hy => ho y (by simp at hy ⊢; exact Or.inr hy)
    have hko' : ∀ y, Operand.slot y ∈ os → keep y = true := fun y hy => hko y (List.mem_cons_of_mem _ hy)
    have shift : ∀ i, 0 < i → (o :: os)[i]?.getD (Operand.imm 0) = os[i - 1]?.getD (.imm 0) :=
      fun i hi => by cases i <;> simp_all
    cases he : ent l && !isC C.k C.c o
    · obtain ⟨t', r2, m2, w2, sp2, ok2, v2, k2⟩ := Laws.run_cLoads hL hO hE hM hok hjW hgW ent os
        (l + 1) t hS ho' (by omega) (by omega) hko'
      refine ⟨t', by simpa [cLoads, he] using r2, m2, w2, sp2, ok2, fun i hi hei hci => ?_,
        fun r hr => k2 r fun i hi h1 h2 => ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp at hei hci; simp [hei, hci] at he
        · rw [shift i hi0] at hci ⊢
          have := v2 (i - 1) (by simp at hi; omega) (by rw [← hei]; congr 1; omega) hci
          rwa [show l + 1 + (i - 1) = l + i by omega] at this
      · have := hr (i + 1) (by simp; omega) (by rw [← h1]; congr 1; omega) (by simpa using h2)
        rwa [show l + (i + 1) = l + 1 + i by omega] at this
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
      obtain ⟨t1, r1, m1, w1, sp1, ok1, v1, k1⟩ := hL.run_argReg (oracle := oracle) hO hE hM hok hS hjW hgW
        (Nat.le_refl _) (x := l) (by omega) (fun h => absurd h (by omega)) (o := o)
        (fun y hy => ho y (by simp at hy ⊢; exact Or.inl hy)) (fun y hy => hko y (hy ▸ List.mem_cons_self))
        (fun y hy h1 h2 => by subst hy; simp [isC, h1, h2] at he)
      have hne : ∀ x, x < C.k + C.c → x ≠ l → O.preg x ≠ O.preg l := fun x hx hxl e =>
        hxl (hO.preg_inj x l hx (by omega) e)
      obtain ⟨t', r2, m2, w2, sp2, ok2, v2, k2⟩ := Laws.run_cLoads hL hO hE hM hok hjW hgW ent os
        (l + 1) t1 (hL.argSt_next hS m1 w1 sp1 ok1
          (fun r hr => k1 r fun e => hL.cb_preg l (by omega) (e ▸ hr)) (Nat.le_refl _)
          fun x hx _ => k1 _ (hne x (by omega) (by omega))) ho' (by omega) (by omega) hko'
      refine ⟨t', by simp only [cLoads, he, Bool.not_false, Bool.and_self, ite_true]
                     rw [runIs_append, r1, Option.bind_some, r2],
        m2.trans m1, w2.trans w1, sp2.trans sp1, ok2, fun i hi hei hci => ?_, fun r hr => ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [Nat.add_zero, k2 _ fun i hi _ _ => hne _ (by omega) (by omega)]; exact v1
        · rw [shift i hi0] at hci ⊢
          have := v2 (i - 1) (by simp at hi; omega) (by rw [← hei]; congr 1; omega) hci
          rwa [show l + 1 + (i - 1) = l + i by omega] at this
      · rw [k2 r fun i hi h1 h2 => by
            have := hr (i + 1) (by simp; omega) (by rw [← h1]; congr 1; omega) (by simpa using h2)
            rwa [show l + (i + 1) = l + 1 + i by omega] at this,
          k1 r fun e => hr 0 (by simp) (by simpa using he.1) (by simpa using he.2) e.symm]

/-- Register copies run one after another leave the registers as `PMove.run` does. -/
theorem run_mvs (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} :
    ∀ (mvs : List (O.Reg × O.Reg)) (t : MState A.isa.Regs), (∀ p ∈ mvs, O.ldOk p.1) →
    t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (mvs.flatMap fun p => O.mv p.1 p.2) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      ∀ r, O.get t'.regs r = PMove.run (O.get t.regs) mvs r
  | [], t, _, _, hOk => ⟨t, rfl, rfl, rfl, rfl, hOk, fun _ => rfl⟩
  | (d, r) :: mvs, t, hd, hh, hOk => by
    obtain ⟨t₁, h1, m1, w1, sp1, ok1, v1, k1⟩ :=
      hE.run_mv (oracle := oracle) (r := r) (hd _ List.mem_cons_self) hh hOk
    obtain ⟨t', h2, m2, w2, sp2, ok2, v2⟩ := run_mvs hE mvs t₁
      (fun p hp => hd p (List.mem_cons_of_mem _ hp)) (w1 ▸ hh) ok1
    refine ⟨t', by rw [List.flatMap_cons, runIs_append, h1, Option.bind_some, h2], m2.trans m1,
      w2.trans w1, sp2.trans sp1, ok2, fun q => ?_⟩
    rw [v2, PMove.run]
    congr 1; funext q'
    simp only [PMove.step]
    split
    · subst q'; exact v1
    · exact k1 q' ‹_›

/-- The caller-saved register arguments: the moves `mvs` of the parallel move from caller-saved
registers, through `tmpA`, then `cLoads`. Each caller-saved location of the callee that `ent`
names gets its argument, and no register but `tmpA` and those locations' changes. -/
theorem Laws.run_cArgs (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {j' W G : Nat}
    {args : List Operand} {keep ent : Nat → Bool} {mem : Memory} {mvs : List (O.Reg × O.Reg)}
    (hjW : j' + W < j) (hkW : min C.k G ≤ W) (hargs : args.length ≤ G)
    (ho : Lin.OpsBelow args fn.frame) (hka : ∀ y, Operand.slot y ∈ args → keep y = true)
    (hseq : CO.cSeq C.k C.c G args ent = some mvs) {t : MState A.isa.Regs}
    (hS : ArgSt CO C lo N j j' W (min C.k G) (min C.k G) keep m mem t)
    (hC : ∀ y, C.k ≤ y → y < C.k + C.c → O.get t.regs (O.preg y) = O.get m.regs (O.preg y)) :
    ∃ t', runIs abi oracle (mvs.flatMap (fun p => O.mv p.1 p.2) ++
        CO.cLoads C.k C.c W (min C.k G) ent C.k (cArgs C.k C.c G args)) t = some t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧ A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      (∀ x, C.k ≤ x → x < C.k + C.c → x < G → ent x = true →
        O.get t'.regs (O.preg x) = (args.map (Operand.eval s.frame)).getD x 0) ∧
      ∀ r, r ≠ CO.tmpA → (∀ x, C.k ≤ x → x < C.k + C.c → x < G → ent x = true → O.preg x ≠ r) →
        O.get t'.regs r = O.get t.regs r := by
  have hlen := cArgs_length (k := C.k) (c := C.c) hargs
  have hinj : ∀ x y, x < C.k + C.c → y < C.k + C.c → O.preg x = O.preg y → x = y :=
    fun x y hx hy e => hO.preg_inj x y hx hy e
  have hnd := cMoves_nodup (loc := O.preg) (d := CO.tmpA) hinj ent C.k (cArgs C.k C.c G args)
    (by omega)
  have htmp : ∀ p ∈ cMoves O.preg CO.tmpA C.k C.c ent C.k (cArgs C.k C.c G args), p.1 ≠ CO.tmpA :=
    fun p hp => by
      obtain ⟨x, -, hx, -, -, he⟩ := cMoves_dst hargs ent hp; rw [he]; exact hL.tmpA_ne x hx
  have hdst : ∀ p ∈ mvs, O.ldOk p.1 := fun p hp => by
    rcases PMove.seq_dst _ hseq p hp with h | ⟨q, hq, he⟩
    · rw [h]; exact hL.tmpA_ld
    · obtain ⟨x, -, hx, -, -, he'⟩ := cMoves_dst hargs ent hq; rw [← he, he']; exact hO.ld_preg x hx
  obtain ⟨t1, r1, m1, w1, sp1, ok1, g1⟩ := run_mvs (oracle := oracle) hE mvs t hdst hS.halted hS.ok
  have hpar : ∀ r, r ≠ CO.tmpA → O.get t1.regs r =
      PMove.par (O.get t.regs) (cMoves O.preg CO.tmpA C.k C.c ent C.k (cArgs C.k C.c G args)) r :=
    fun r hr => by rw [g1]; exact PMove.seq_run _ hnd htmp hseq _ r hr
  have hkeep1 : ∀ r, r ≠ CO.tmpA →
      (∀ x, C.k ≤ x → x < C.k + C.c → x < G → ent x = true → O.preg x ≠ r) →
      O.get t1.regs r = O.get t.regs r := fun r hr hn => by
    rw [hpar r hr]
    exact PMove.par_of_not _ fun s' hs => by
      obtain ⟨x, h1, h2, h3, h4, he⟩ := cMoves_dst hargs ent hs; exact hn x h1 h2 h3 h4 he.symm
  have hk1 : ∀ y, y < C.k → O.get t1.regs (O.preg y) = O.get t.regs (O.preg y) := fun y hy =>
    hkeep1 _ (hL.tmpA_ne y (by omega)) fun x h1 h2 _ _ e => by
      have := hinj x y h2 (by omega) e; omega
  obtain ⟨t', r2, m2, w2, sp2, ok2, v2, k2⟩ := hL.run_cLoads (oracle := oracle) hO hE hM hok hjW hkW ent
    (cArgs C.k C.c G args) C.k t1
    (hL.argSt_next hS m1 w1 sp1 ok1 (fun r hr => hkeep1 r (fun e => hL.cb_tmpA (e ▸ hr))
      fun x _ hx _ _ e => hL.cb_preg x hx (e ▸ hr)) (Nat.le_refl _) fun x hx _ => hk1 x hx)
    (cArgs_below ho) (Nat.le_refl _) (by omega) (fun y hy => hka y (cArgs_slot hy))
  refine ⟨t', by rw [runIs_append, r1, Option.bind_some, r2], m2.trans m1, w2.trans w1,
    sp2.trans sp1, ok2, fun x h1 h2 h3 h4 => ?_, fun r hr hn => ?_⟩
  · have hi : x - C.k < (cArgs C.k C.c G args).length := by omega
    have hxk : C.k + (x - C.k) = x := by omega
    obtain ⟨o, hoi⟩ : ∃ o, (cArgs C.k C.c G args)[x - C.k]? = some o :=
      ⟨_, List.getElem?_eq_getElem hi⟩
    have hval := cArgs_val (k := C.k) (c := C.c) hargs s.frame hi
    rw [hoi, Option.getD_some, hxk] at hval
    rw [← hval]
    cases hc : isC C.k C.c o
    · have := v2 (x - C.k) hi (by rw [hxk]; exact h4) (by rw [hoi]; exact hc)
      rwa [hxk, hoi] at this
    · rw [k2 _ fun i hi' _ hc' e => by
          have := hinj _ _ (by omega) (by omega) e
          rw [show i = x - C.k by omega, hoi, Option.getD_some, hc] at hc'; cases hc']
      rw [hpar _ (hL.tmpA_ne x h2), par_cMoves hinj hargs ent _ h1 h3 h4 hoi hc h2]
      cases o with
      | imm w => simp [isC] at hc
      | slot y =>
        simp only [isC, Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [show oreg O.preg CO.tmpA (.slot y) = O.preg y from rfl, hC y hc.1 hc.2,
          hO.get_preg hM hc.2 (cArgs_below ho y (List.mem_of_getElem? hoi))]; rfl
  · rw [k2 r fun i hi h1 h2 e => hn (C.k + i) (by omega) (by omega) (by omega) h1 e, hkeep1 r hr hn]

/-- The code of an argument load is straight-line code. -/
theorem Laws.straight_argReg (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') (oracle : Oracle) {W n x : Nat} (hx : x < C.k + C.c)
    (o : Operand) : ∀ i ∈ CO.argReg C.k C.c W n x o, StraightC C abi oracle i := by
  have hd := hO.ld_preg x hx
  cases o with
  | imm w => exact hO.straight_ld oracle _ _ hd
  | slot y =>
    simp only [argReg]
    split
    · split
      · exact hL.straight_ldC oracle _ _ _ hd
      · split
        · simp
        · exact hE.straight_mv oracle _ _ hd
    · split
      · exact hE.straight_mv oracle _ _ hd
      · exact hL.straight_ldF oracle _ _ hd

/-- The instructions of a call sequence are straight-line code. -/
theorem Laws.straight_callOps (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') (oracle : Oracle) (G : Nat) (args : List Operand)
    (keep ent : Nat → Bool) : ∀ i ∈ CO.callOps C.k C.c G args keep ent, StraightC C abi oracle i := by
  have hs : ∀ W x n, x + n ≤ C.k → ∀ i ∈ CO.saves W keep x n, StraightC C abi oracle i := by
    intro W x n; induction n generalizing x with
    | zero => simp [saves]
    | succ n ih =>
      intro h
      simp only [saves, List.forall_mem_append]
      exact ⟨by split; exact hL.straight_stC oracle _ _ _ (hL.preg_st x (by omega)); simp,
        ih (x + 1) (by omega)⟩
  have hm : ∀ W l os, ∀ i ∈ CO.argMems C.c W ent l os, StraightC C abi oracle i := by
    intro W l os; induction os generalizing l with
    | nil => simp [argMems]
    | cons o os ih =>
      simp only [argMems, argMem, List.forall_mem_append]
      exact ⟨by split; exact List.forall_mem_append.2 ⟨hL.straight_srcA oracle o,
        hL.straight_stC oracle _ _ _ (hL.srcA_st o)⟩; simp, ih (l + 1)⟩
  have hr : ∀ W l os, l + os.length ≤ C.k + C.c →
      ∀ i ∈ CO.argRegs C.k C.c W ent l os, StraightC C abi oracle i := by
    intro W l os; induction os generalizing l with
    | nil => simp [argRegs]
    | cons o os ih =>
      intro h
      simp only [argRegs, List.forall_mem_append]
      simp only [List.length_cons] at h
      exact ⟨by split; exact hL.straight_argReg hO hE oracle (by omega) o; simp, ih (l + 1) (by omega)⟩
  have hl : ∀ W g l os, l + os.length ≤ C.k + C.c →
      ∀ i ∈ CO.cLoads C.k C.c W g ent l os, StraightC C abi oracle i := by
    intro W g l os; induction os generalizing l with
    | nil => simp [cLoads]
    | cons o os ih =>
      intro h
      simp only [cLoads, List.forall_mem_append]
      simp only [List.length_cons] at h
      exact ⟨by split; exact hL.straight_argReg hO hE oracle (by omega) o; simp, ih (l + 1) (by omega)⟩
  have hv : ∀ i ∈ ((CO.cSeq C.k C.c G args ent).getD []).flatMap (fun p => O.mv p.1 p.2),
      StraightC C abi oracle i := by
    cases h : CO.cSeq C.k C.c G args ent with
    | none => simp
    | some mvs =>
      intro i hi
      obtain ⟨p, hp, hi⟩ := List.mem_flatMap.1 hi
      refine hE.straight_mv oracle _ _ ?_ i hi
      rcases PMove.seq_dst _ h p hp with h | ⟨q, hq, he⟩
      · rw [h]; exact hL.tmpA_ld
      · obtain ⟨i, hi, -, -, rfl⟩ := mem_cMoves ent C.k _ hq
        rw [← he]
        have := cArgs_length (k := C.k) (c := C.c) (G := G) (args := padArgs G args)
          (by simp [padArgs_length])
        exact hO.ld_preg _ (by
          have h2 : (cArgs C.k C.c G args).length ≤ C.c := by
            simp only [cArgs, List.length_take]; omega
          omega)
  intro i hi
  simp only [callOps, List.mem_append] at hi
  rcases hi with ((((hi | hi) | hi) | hi) | hi) | hi
  · exact hL.straight_pre oracle _ i hi
  · exact hs _ _ _ (by omega) i hi
  · exact hm _ _ _ i hi
  · exact hr _ _ _ (by simp [padArgs_length]; omega) i hi
  · exact hv i hi
  · exact hl _ _ _ _ (by
      simp only [cArgs, List.length_take, List.length_drop, padArgs_length]; omega) i hi

variable (CO C) in
/-- What the call sequence `callOps` for a callee of `G` slots leaves when run from a related
state `m`. The callee frame at word `j'` holds the saved location registers in its words below
`min k G` and the memory arguments in the words of its slots. Every word from `j` on and the stack
pointer are kept, the location registers below `min (k + c) G` that `ent` names hold their
arguments, and the other location registers are kept. -/
structure CallSt (lo N j j' G : Nat) (args : List Operand) (keep ent : Nat → Bool)
    (fr : Flat.Frame) (m t : MState A.isa.Regs) : Prop where
  stored : Stored lo N m t
  sp : A.isa.sp t.regs = A.isa.sp m.regs
  ok : O.Ok t
  cbase : CO.CBase lo j' (frameW C.k C.c G) t.regs
  saves : ∀ x, x < min C.k G → keep x = true → word t.mem lo (j' + x) = O.get m.regs (O.preg x)
  margs : ∀ x, min (C.k + C.c) G ≤ x → x < G → ent x = true →
    word t.mem lo (j' + x - C.c) = (args.map (Operand.eval fr)).getD x 0
  keep : ∀ q, j ≤ q → q < N → word t.mem lo q = word m.mem lo q
  regs : ∀ x, x < C.k + C.c → O.get t.regs (O.preg x) =
    if x < min (C.k + C.c) G ∧ ent x = true then (args.map (Operand.eval fr)).getD x 0
    else O.get m.regs (O.preg x)

variable (CO C) in
/-- Proof-only evidence: what the first three pieces of the call sequence for a callee of `G`
slots (the frame addressing, the saves and the memory arguments) leave when run from a related
state `m`. -/
structure CallFront (lo N j j' G : Nat) (args : List Operand) (keep ent : Nat → Bool)
    (fr : Flat.Frame) (m t : MState A.isa.Regs) : Prop where
  /-- The memory stays a frame of the old one and the world is unchanged. -/
  stored : Stored lo N m t
  /-- The stack pointer is kept. -/
  sp : A.isa.sp t.regs = A.isa.sp m.regs
  /-- The selector's invariant on the machine state holds. -/
  ok : O.Ok t
  /-- The callee frame's addressing is set up. -/
  cbase : CO.CBase lo j' (frameW C.k C.c G) t.regs
  /-- Every location register is kept. -/
  keeps : O.Keeps (C.k + C.c) m.regs t.regs
  /-- The callee frame's words below `min k G` that `keep` names hold the saved registers. -/
  saves : ∀ x, x < min C.k G → keep x = true → word t.mem lo (j' + x) = O.get m.regs (O.preg x)
  /-- The memory arguments are in the words of the callee's slots. -/
  margs : ∀ x, min (C.k + C.c) G ≤ x → x < G → ent x = true →
    word t.mem lo (j' + x - C.c) = (args.map (Operand.eval fr)).getD x 0
  /-- Every word from `j` on is kept. -/
  keep : ∀ q, j ≤ q → q < N → word t.mem lo q = word m.mem lo q

/-- The frame addressing, the saves and the memory arguments of the call sequence run from a
related state and leave the state `CallFront` describes. The proof chains the laws of the three
pieces. -/
theorem Laws.run_callFront (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {gf : Lin.Fn}
    (hgok : D.fnOk gf = true) {j' : Nat} (hj : j' + C.next gf = j) {args : List Operand}
    (hargs : args.length ≤ gf.frame) (hbelow : Lin.OpsBelow args fn.frame) (keep ent : Nat → Bool) :
    ∃ t, runIs abi oracle (CO.pre (frameW C.k C.c gf.frame) ++
        CO.saves (frameW C.k C.c gf.frame) keep 0 (min C.k gf.frame) ++
        CO.argMems C.c (frameW C.k C.c gf.frame) ent (min (C.k + C.c) gf.frame)
          ((padArgs gf.frame args).drop (min (C.k + C.c) gf.frame))) m = some t ∧
      CallFront CO C lo N j j' gf.frame args keep ent s.frame m t := by
  -- the frame bounds
  obtain ⟨W, hW⟩ : ∃ W, frameW C.k C.c gf.frame = W := ⟨_, rfl⟩
  have hWG : W = min gf.frame C.k + (gf.frame - (C.k + C.c)) := by rw [← hW]; rfl
  have hjN := (matchAt_room hM).1
  have hgt := hL.fw_lt_next gf
  rw [hL.fw_eq, hW] at hgt
  have hjW : j' + W < j := by omega
  have hlen := padArgs_length gf.frame args
  -- the three pieces in turn
  obtain ⟨t0, r0, m0, w0, sp0, ok0, hB0, k0⟩ := hL.run_pre (oracle := oracle) (j' := j') hgok
    (by rw [hj]; exact hM.sp) (by omega) hM.region hM.halted (hO.ok_match hM)
  rw [hW] at r0 hB0
  obtain ⟨t1, r1, hS1, sp1, ok1, hB1, k1, hq1, hv1⟩ := hL.run_saves (oracle := oracle) keep
    (show j' + W < N by omega) (min C.k gf.frame) 0 t0 hB0 (m0 ▸ hM.region) (w0 ▸ hM.halted) ok0
    (by omega) (by omega)
  have hK1 : O.Keeps (C.k + C.c) m.regs t1.regs := fun y hy => (k1 y hy).trans (k0 y hy)
  obtain ⟨t2, r2, hS2, sp2, ok2, hB2, hK2, hq2, hv2⟩ := hL.run_argMems (oracle := oracle) hO hM hok hjW ent
    ((padArgs gf.frame args).drop (min (C.k + C.c) gf.frame)) (min (C.k + C.c) gf.frame) t1 hB1
    hS1.region (fun i h h' => by rw [hq1 i h' (by omega), m0]) (sp1.trans (sp0.trans rfl))
    (hS1.world ▸ w0 ▸ hM.halted) ok1 hK1
    (fun y hy => padArgs_below hbelow y (List.mem_of_mem_drop hy)) (by simp [hlen]; omega)
    (by
      by_cases h : C.k + C.c ≤ gf.frame
      · exact Or.inr (by omega)
      · exact Or.inl (by simp [hlen]; omega))
  refine ⟨t2, by rw [hW, runIs_append, runIs_append, r0, Option.bind_some, r1, Option.bind_some, r2],
    (Stored.of_eq hM.region m0 w0).trans (hS1.trans hS2), sp2.trans (sp1.trans sp0), ok2,
    hW ▸ hB2, fun y hy => (hK2 y hy).trans (hK1 y hy), fun y hy hky => ?_, fun x h1 h2 he => ?_,
    fun i h h' => by rw [hq2 i h' (by simp [hlen]; omega), hq1 i h' (by omega), m0]⟩
  · rw [hq2 _ (by omega) (by simp only [List.length_drop, hlen]; omega),
      hv1 y (by omega) (by omega) hky, k0 y (by omega)]
  · have hkx : C.k + C.c ≤ x := by omega
    have := hv2 (x - min (C.k + C.c) gf.frame) (by simp [hlen]; omega)
      (by rw [show min (C.k + C.c) gf.frame + (x - min (C.k + C.c) gf.frame) = x by omega]; exact he)
    rw [show min (C.k + C.c) gf.frame + (x - min (C.k + C.c) gf.frame) - C.c = x - C.c by omega,
      pad_drop hargs h1 h2] at this
    rw [show j' + x - C.c = j' + (x - C.c) by omega, this]

/-- The call sequence before the transfer sets up the callee frame's addressing, runs the saves,
the memory arguments while the caller's registers are in place, then the preserved register
arguments and the caller-saved ones, and leaves the state `CallSt` describes. -/
theorem Laws.run_callOps (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {gf : Lin.Fn}
    (hgok : D.fnOk gf = true) {j' : Nat} (hj : j' + C.next gf = j) {args : List Operand}
    (hargs : args.length ≤ gf.frame) (hbelow : Lin.OpsBelow args fn.frame) {keep : Nat → Bool}
    (hka : ∀ y, Operand.slot y ∈ args → keep y = true) {ent : Nat → Bool}
    {mvs : List (O.Reg × O.Reg)} (hseq : CO.cSeq C.k C.c gf.frame args ent = some mvs) :
    ∃ t, runIs abi oracle (CO.callOps C.k C.c gf.frame args keep ent) m = some t ∧
      CallSt CO C lo N j j' gf.frame args keep ent s.frame m t := by
  obtain ⟨W, hW⟩ : ∃ W, frameW C.k C.c gf.frame = W := ⟨_, rfl⟩
  have hWG : W = min gf.frame C.k + (gf.frame - (C.k + C.c)) := by rw [← hW]; rfl
  have hjN := (matchAt_room hM).1
  have hgt := hL.fw_lt_next gf
  rw [hL.fw_eq, hW] at hgt
  have hjW : j' + W < j := by omega
  have hmm := Nat.min_le_left C.k gf.frame
  have hmG : min C.k gf.frame ≤ W := by omega
  have hlen := padArgs_length gf.frame args
  -- the frame addressing, the saves and the memory arguments
  obtain ⟨t2, r2, F⟩ := hL.run_callFront (oracle := oracle) hO hM hok hgok hj hargs hbelow keep ent
  rw [hW] at r2
  have hS2 := F.stored
  have hsp2 := F.sp
  have hK2' := F.keeps
  have hsv := F.saves
  have hwd2 := F.keep
  have hB2 : CO.CBase lo j' W t2.regs := hW ▸ F.cbase
  -- the register arguments
  obtain ⟨t3, r3, m3, w3, sp3, ok3, hv3, hk3, ho3⟩ := hL.run_argRegs (oracle := oracle) hO hE hM hok
    (g := min C.k gf.frame) (mem := t2.mem) hjW hmm hmG ent
    ((padArgs gf.frame args).take (min C.k gf.frame)) 0 t2
    ⟨rfl, hS2.region, hsp2, hS2.world ▸ hM.halted, F.ok, hB2, hsv, hwd2,
      fun x hx _ => hK2' x (by omega)⟩
    (fun y hy => padArgs_below hbelow y (List.mem_of_mem_take hy)) (by simp [hlen])
    (fun y hy => hka y (slot_of_pad hy)) (fun y _ hy => hK2' y hy)
  have hcb3 : ∀ r ∈ CO.cbRegs, O.get t3.regs r = O.get t2.regs r := fun r hr =>
    ho3 r fun x hx e => hL.cb_preg x hx (e ▸ hr)
  have hB3 := hL.cbase_keep hB2 sp3 hcb3
  obtain ⟨t4, r4, m4, w4, sp4, ok4, hv4, hk4⟩ := hL.run_cArgs (oracle := oracle) hO hE hM hok hjW hmG hargs
    hbelow hka hseq (mem := t2.mem) (t := t3)
    ⟨m3, hS2.region, sp3.trans hsp2, by rw [w3]; exact hS2.world ▸ hM.halted, ok3,
      hB3, hsv, hwd2, fun x hx hlx => by
        rw [hk3 x (by omega) (Or.inr (Or.inl (by simp [hlen]; omega)))]; exact hK2' x (by omega)⟩
    (fun y h1 h2 => (hk3 y h2 (Or.inr (Or.inl (by simp [hlen]; omega)))).trans (hK2' y h2))
  rw [runIs_append] at r4
  have hcb4 : ∀ r ∈ CO.cbRegs, O.get t4.regs r = O.get t3.regs r := fun r hr =>
    hk4 r (fun e => hL.cb_tmpA (e ▸ hr)) fun x _ hx _ _ e => hL.cb_preg x hx (e ▸ hr)
  refine ⟨t4, by
      unfold callOps
      rw [hW, hseq, Option.getD_some, runIs_append, runIs_append, runIs_append, r2,
        Option.bind_some, r3, Option.bind_some]
      exact r4,
    ⟨hS2.trans ((Stored.of_eq hS2.region m3 w3).trans (Stored.of_eq (m3 ▸ hS2.region) m4 w4)),
      sp4.trans (sp3.trans hsp2), ok4, by rw [hW]; exact hL.cbase_keep hB3 sp4 hcb4,
      fun x hx hk => by rw [m4, m3]; exact hsv x hx hk, fun x h1 h2 he => ?_,
      fun q h1 h2 => by rw [m4, m3]; exact hwd2 q h1 h2, fun x hx => ?_⟩⟩
  · rw [m4, m3]; exact F.margs x h1 h2 he
  · by_cases hxk : x < C.k
    · have hkeep4 := hk4 (O.preg x) (hL.tmpA_ne x hx) fun y h1 _ _ _ e =>
        absurd (hO.preg_inj y x (by omega) hx e) (by omega)
      rw [hkeep4]
      split
      · rename_i hxm
        have := hv3 x (by simp [hlen]; omega) (by simpa using hxm.2); rw [Nat.zero_add] at this
        rw [this, pad_take hargs (show x < min C.k gf.frame by omega) (Nat.min_le_right C.k gf.frame)]
      · rename_i hxm
        rw [hk3 x hx (by
          by_cases h : x < min C.k gf.frame
          · exact Or.inr (Or.inr (by simpa [h, show x < min (C.k + C.c) gf.frame by omega] using hxm))
          · exact Or.inr (Or.inl (by simp [hlen]; omega)))]
        exact hK2' x hx
    · split
      · rename_i hxm; exact hv4 x (by omega) hx (by omega) hxm.2
      · rename_i hxm
        rw [hk4 _ (hL.tmpA_ne x hx) fun y h1 h2 h3 h4 e => by
            have := hO.preg_inj y x h2 hx e; subst this; exact hxm ⟨by omega, h4⟩,
          hk3 x hx (Or.inr (Or.inl (by simp [hlen]; omega)))]
        exact hK2' x hx

variable (abi O C) in
/-- Proof-only evidence: what the transfer of a call block and the callee's entry leave in the
machine state `t₃`, reached from `m` at cycle `cy` in `n` steps through the state `t` that the
call sequence left. The callee frame's base is word `j'`, and its word `j' + W` holds the return
address unless `lra` says the return address register does. -/
structure CallEntered (oracle : Oracle) (symTab : String → Option UInt64) (lo N j' W cy n : Nat)
    (lra : Bool) (pcEnd retAddr : UInt64) (m t t₃ : MState A.isa.Regs) : Prop where
  /-- The run from `m`, with the stack pointer at or above word `j'` throughout. -/
  leg : Leg abi oracle (SpFrom lo N j') m cy n t₃
  /-- The memory stays a frame of the old one. -/
  frame : Memory.Frame m.mem t₃.mem
  /-- The world is unchanged. -/
  world : t₃.world = m.world
  /-- The memory below the stack region is unchanged. -/
  low : LowSame lo m.mem t₃.mem
  /-- The stack region is still mapped. -/
  region : Region t₃.mem lo N
  /-- The program counter is past the callee's entry. -/
  pc : A.isa.pc t₃.regs = pcEnd
  /-- The stack pointer is at the callee frame's base. -/
  sp : A.isa.sp t₃.regs = wa lo j'
  /-- The return address is in the return address register or the frame's top word. -/
  ra : (if lra = true then C.ra t₃.regs else word t₃.mem lo (j' + W)) = retAddr
  /-- The registers the convention reserves hold their values. -/
  regOk : C.regOk symTab t₃.regs
  /-- Every word of the stack region but the return address word is as the call sequence left it. -/
  words : ∀ q, q < N → q ≠ j' + W → word t₃.mem lo q = word t.mem lo q
  /-- Every location register is as the call sequence left it. -/
  regs : ∀ y, y < C.k + C.c → C.reg t₃.regs y = O.get t.regs (O.preg y)

/-- The call sequence's machine instructions, the transfer to the callee and the callee's entry
run from a related state `m` and leave the state `CallEntered` describes. The proof runs the three
pieces in turn and composes their legs. -/
theorem Laws.run_callEntry (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {g : Nat} {gf : Lin.Fn}
    {fg : Asm.Fn A} {ag : UInt64} {j' W cy : Nat} {args : List Operand} {keep ent : Nat → Bool}
    {t : MState A.isa.Regs} {rest : List A.SInstr}
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
      (List.map O.op (CO.callOps C.k C.c gf.frame args keep ent) ++ ([CO.xfer g] ++ rest)))
    (hrun : runIs abi oracle (CO.callOps C.k C.c gf.frame args keep ent) m = some t)
    (hCS : CallSt CO C lo N j j' gf.frame args keep ent s.frame m t)
    (hentry : SeqAt m.mem (fg.refAddr symTab ag) ag (CO.entry (C.lra gf) W))
    (hfg : fg ∈ AP.funs) (hag : symTab fg.name = some ag) (hsymg : symTab (fnSym g) = some ag)
    (hokg : C.ok ag lo j') (hW : frameW C.k C.c gf.frame = W) (hj : j' + C.next gf = j)
    (hgt : W < C.next gf) :
    ∃ t₃, CallEntered O abi C oracle symTab lo N j' W cy
      ((CO.callOps C.k C.c gf.frame args keep ent).length + 1 + (CO.entry (C.lra gf) W).length)
      (C.lra gf) (ag + UInt64.ofNat (Asm.seqSize A (CO.entry (C.lra gf) W)))
      (a + UInt64.ofNat (f.labelOff s.pc) +
          UInt64.ofNat (Asm.seqSize A (List.map O.op (CO.callOps C.k C.c gf.frame args keep ent))) +
        UInt64.ofNat (Asm.seqSize A [CO.xfer g])) m t t₃ := by
  have hjN := (matchAt_room hM).1
  -- the call sequence
  obtain ⟨hc₁, hc₂⟩ := seqAt_append hl hcode
  obtain ⟨hc₂, -⟩ := seqAt_append hl hc₂
  obtain ⟨hrunA, hFA, hpcA, hallA⟩ := Ops.run_ops (oracle := oracle) hO hl hil cy hc₁ hM.rip hM.wx
    (hL.straight_callOps hO hE oracle _ _ _ _) hrun
  have hsp₁ : A.isa.sp t.regs = wa lo j := hCS.sp.trans hM.sp
  have hR₁ := hCS.stored.region
  have hwx₁ := hFA.wxorx hM.wx
  have hh₁ : t.world.halted = false := hCS.stored.world ▸ hM.halted
  -- the transfer
  have hc₂' : SeqAt t.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc) +
      UInt64.ofNat (Asm.seqSize A ((CO.callOps C.k C.c gf.frame args keep ent).map O.op)))
      [CO.xfer g] := by
    obtain ⟨ins, code, h1, h2, h3⟩ := hc₂; exact ⟨ins, code, h1, h2, codeAt_frame hM.wx hFA _ _ h3⟩
  obtain ⟨t₂, L₂, hpc₂, hra₂, hw₂, hF₂, hlow₂, hR₂, hq₂, hk₂, hB₂⟩ := hL.run_xfer (oracle := oracle)
    (cy := cy + (CO.callOps C.k C.c gf.frame args keep ent).length) (ag := ag) (N := N)
    (hW ▸ hCS.cbase) hc₂' hsymg hpcA hW (by omega) hR₁ hwx₁ hh₁ hCS.ok
  -- the callee's entry
  have hF₀₂ : Memory.Frame m.mem t₂.mem := hFA.trans hF₂
  have hentry' : SeqAt t₂.mem (fg.refAddr symTab ag) ag (CO.entry (C.lra gf) W) := by
    obtain ⟨ins, code, h1, h2, h3⟩ := hentry; exact ⟨ins, code, h1, h2, codeAt_frame hM.wx hF₀₂ _ _ h3⟩
  obtain ⟨t₃, L₃, hpc₃, hsp₃, hra₃, hw₃, hF₃, hlow₃, hR₃, hq₃, hk₃, hB₃⟩ := hL.run_entry (oracle := oracle)
    (cy := cy + (CO.callOps C.k C.c gf.frame args keep ent).length + 1) (symTab := symTab) hra₂ hentry'
    (fun _ => rfl) hpc₂ (hM.syms fg hfg ag hag) hokg hW (by omega) hR₂
    (hF₂.wxorx hwx₁) (hw₂ ▸ hh₁)
  have L : Leg abi oracle (SpFrom lo N j') m cy
      ((CO.callOps C.k C.c gf.frame args keep ent).length + 1 + (CO.entry (C.lra gf) W).length) t₃ :=
    (Leg.trans ⟨hrunA, hallA.mono fun x hx => ⟨j, by omega, hjN, hx.trans hM.sp⟩⟩ L₂).trans L₃
  have hFm : Memory.Frame m.mem t₃.mem := hF₀₂.trans hF₃
  have hwd : ∀ q, q < N → q ≠ j' + W → word t₃.mem lo q = word t.mem lo q := fun q hq hne => by
    rw [hq₃ q hq hne, hq₂ q hq hne]
  have hkr : ∀ y, y < C.k + C.c → C.reg t₃.regs y = O.get t.regs (O.preg y) := fun y hy => by
    rw [hO.reg_get _ _ hy, hk₃ y hy, hk₂ y hy]
  exact ⟨t₃, L, hFm, by rw [hw₃, hw₂, hCS.stored.world], hCS.stored.low.trans (hlow₂.trans hlow₃), hR₃,
    hpc₃, hsp₃, hra₃, hB₃, hwd, hkr⟩


/-- The case `call g args d`. The call block and the callee's entry run from a related state to
the callee's first label, related to the Lin state after the call up to the locations that the
call does not keep. -/
theorem Laws.sim_call (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    (hsel : select D P = .ok AP) (hwf : P.Wf) (hB : C.need P ≤ 8 * N) :
    StepOkAt abi C P AP symTab lo N (C.flex P) cnt fun i => ∃ g args d, i = .call g args d ∧ HasCode P g := by
  intro oracle costModel s s' m cy fn f a j ins _ hM hi ⟨g, args, d, he, hcg⟩ hs
  subst he
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨hg, hargs, gf, hgf, hal, hdr⟩ := hC.wf
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_call, hgf] at hsi
  simp only [callBlock, ite_eq_left hal] at hsi
  split at hsi
  rotate_left
  · cases hsi
  rename_i rw hsome hrw
  obtain ⟨mvs, hseq⟩ := Option.isSome_iff_exists.1 hsome
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  obtain ⟨_, _, _, hk', -⟩ := select_spec hsel
  obtain ⟨fg, hfg, hsfg⟩ := hk' g gf hgf
  -- the callee's symbol is assigned, because the call to it resolves
  have hcode₀ := hC.code
  simp only [callIs, List.append_assoc] at hcode₀
  obtain ⟨ag, hag⟩ := hL.xfer_sym (seqAt_append hl (seqAt_append hl hcode₀).2).1
  rw [show f.refAddr symTab a (.sym (fnSym g)) = symTab (fnSym g) from rfl, ← hsfg.name] at hag
  obtain ⟨ag, hag, hentry, _⟩ := fn_code hl hM.loaded (List.mem_of_getElem? hfg) hag
  rw [hsfg.entry, hL.sel_entry gf (hcg gf hgf)] at hentry
  have hgok := hsfg.ok
  have hok := hC.sel.ok
  have hjN := (matchAt_room hM).1
  have hnext : C.next gf ≤ j := by
    have := hM.room_call hB hi hg hgf; have := C.next_le gf; omega
  obtain ⟨j', hj⟩ : ∃ j', j' + C.next gf = j := ⟨j - C.next gf, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, frameW C.k C.c gf.frame = W := ⟨_, rfl⟩
  have hgt := hL.fw_lt_next gf
  have hWG : W = min gf.frame C.k + (gf.frame - (C.k + C.c)) := by rw [← hW]; rfl
  rw [hL.fw_eq] at hgt; rw [hW] at hgt hentry
  have hfr := calleeFrame_eq hM.hfn
  -- the call sequence, the transfer and the callee's entry
  generalize hkp : RegAlloc.Live.callKeep (C.live.live P) P s.fn s.pc g d args = keep at *
  generalize hent : RegAlloc.Live.liveIn (C.live.live P) g 0 = ent at *
  have hka : ∀ y, Operand.slot y ∈ args → keep y = true := fun y hy => by
    simp [← hkp, RegAlloc.Live.callKeep, RegAlloc.Live.keepCall, hy]
  obtain ⟨t, hrun, hCS⟩ := hL.run_callOps (oracle := oracle) hO hE hM hok hgok hj hal hargs hka hseq
  have hokg : C.ok ag lo j' := by
    rw [show j' = j - C.next gf by omega]
    exact hL.ok_call hM.ok (hM.syms fg (List.mem_of_getElem? hfg) ag hag) hnext
  obtain ⟨t₃, E⟩ := hL.run_callEntry (cy := cy) hO hE hl hil hM hcode₀ hrun hCS hentry
    (List.mem_of_getElem? hfg) hag (by rw [← hsfg.name]; exact hag) hokg hW hj hgt
  simp only [Lin.exec, Option.getD_some, hgf, Option.map_some, hL.fnOk_data gf hsfg.ok,
    Blocks.enterHeap_zero]
  -- the callee's frame as the machine holds it: the arguments in the locations live at entry
  let cf : Flat.Frame := fun x => if ent x then (args.map (Operand.eval s.frame)).getD x 0
    else if x < C.k + C.c then C.reg t₃.regs x else word t₃.mem lo (j' + x - C.c)
  have hM' : MatchAt C P AP symTab lo N ⟨g, 0, cf,
      ⟨s.fn, s.pc + 1, savedFrame lo (C.saves P g) keep t₃.mem j' s.frame, d⟩ :: s.stack, s.mem,
      s.world, s.clock, s.blocks.push 0⟩ t₃ gf fg ag j' := by
    refine matchAt_call hM hi hg hgf hfg hag hj
      ⟨by rw [E.world], E.frame, E.low, E.region,
        hokg,
        by rw [E.pc]; simp only [Asm.Fn.labelOff, hsfg.entry, hL.sel_entry gf (hcg gf hgf), hW,
            Asm.blocksOff, Nat.add_zero],
        E.sp, E.regOk⟩ (fun x hx => ?_) ?_
      (fun q hq hq' => by rw [E.words q hq' (by omega)]; exact hCS.keep q hq hq')
      (fun x hxk hn => by
        have hx : fn.frame ≤ x := Nat.le_of_not_lt fun h =>
          hn ⟨h, hL.full P s.fn x hxk (by rw [hfr]; exact h)⟩
        simp [← hkp, RegAlloc.Live.callKeep, RegAlloc.Live.keepCall, hfr, hx])
      (fun x hx hkx => ?_) (fun x hxk hs => ?_)
    · show (if x < C.k + C.c then C.reg t₃.regs x else word t₃.mem lo (j' + x - C.c)) = cf x
      simp only [cf]
      by_cases hex : ent x = true
      · rw [ite_eq_left hex]
        split
        · rename_i hxk; rw [E.regs x hxk, hCS.regs x hxk, ite_eq_left ⟨by omega, hex⟩]
        · have := slot_lt_frameW (k := C.k) (c := C.c) hx (by omega)
          rw [E.words _ (by omega) (by omega), hCS.margs x (by omega) hx hex]
      · rw [ite_eq_right hex]
    · rw [hL.raW_eq, hW, E.ra, hL.retOff, calleeFrame_eq hgf, hkp, hent, callIs, Asm.seqSize_append]
      simp only [UInt64.ofNat_add, UInt64.add_assoc]
    · have hx := C.saves_lt _ _ _ hx; rw [calleeFrame_eq hgf] at hx
      rw [E.words _ (by omega) (by omega), hCS.saves x hx hkx, hO.reg_get _ _ (by omega)]
    · have hn : ¬ x < min C.k gf.frame := fun h => by
        rw [hL.full P g x hxk (by rw [calleeFrame_eq hgf]; omega)] at hs; cases hs
      rw [E.regs x (by omega), hCS.regs x (by omega), ite_eq_right (fun h => by omega),
        hO.reg_get _ _ (by omega)]
  refine ⟨_, t₃, E.leg.run, Or.inl ⟨_, ?_, gf, fg, ag, j', hM'⟩, fun h => absurd h (by omega),
    E.leg.all.mono fun x ⟨i, h1, h2, h3⟩ => spBound_of_match hM' h1 h2 h3,
    by rw [← hW]; exact hkp ▸ hent ▸ hL.cnt_call s.fn s.pc fn g args d gf hgf⟩
  refine RegAlloc.Live.R_call P (args := args) (F := calleeFrame P s.fn)
    (fun x hx => by simp [cf, ← hent, hx, Flat.Frame.ofList]) fun x hx => ?_
  simp only [savedFrame]
  rw [ite_eq_right fun h => by
    have h2 := h.2; rw [← hkp] at h2; unfold RegAlloc.Live.callKeep at h2; rw [hx] at h2; cases h2]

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
      (∀ q, q < N → (∀ x s, (Sum.inr (Operand.slot x), s) ∈ l → q ≠ jc + x - C.c) →
        word t'.mem lo q = word t.mem lo q) ∧
      ∀ p, ResOk C.c N jc p → resView O C.c lo jc t' p = PMove.run (resView O C.c lo jc t) l p
  | [], t, _, hB, hR, _, _, hOk =>
    ⟨t, rfl, Stored.refl hR, rfl, hOk, hB, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | (p1, p2) :: l, t, hl, hB, hR, hsp, hh, hOk => by
    obtain ⟨hd, r, hr, hrs⟩ := hl _ List.mem_cons_self
    simp only at hd hr; subst hr
    have one : ∃ t₁, runIs abi oracle (RO.emitW d (p1, .inl r)) t = some t₁ ∧ Stored lo N t t₁ ∧
        A.isa.sp t₁.regs = A.isa.sp t.regs ∧ O.Ok t₁ ∧ RO.RBase lo jc d t₁.regs ∧
        (∀ q, q < N → (∀ x, p1 = .inr (.slot x) → q ≠ jc + x - C.c) →
          word t₁.mem lo q = word t.mem lo q) ∧
        ∀ p, ResOk C.c N jc p →
          resView O C.c lo jc t₁ p = PMove.step (resView O C.c lo jc t) p1 (.inl r) p := by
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
              · rw [ite_eq_right (by omega), ite_eq_right hx]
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
      exact PMove.run_congr (G := ResOk C.c N jc) l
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
        word t'.mem lo (jc + x - C.c) = O.get t.regs (RO.resR (x - d))) ∧
      (∀ q, q < N → (∀ x, C.k + C.c ≤ x → d ≤ x → x < d + n → q ≠ jc + x - C.c) →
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
  have par : ∀ p, ResOk C.c N jc p → p ≠ .inl RO.tmpR → resView O C.c lo jc t' p =
      PMove.par (resView O C.c lo jc t₀) (Sel.resMoves RO.resR (O.place (C.k + C.c)) d 0 n) p :=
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
  · have hxF : jc + x - C.c < N := by
      have := slot_lt_frameW (k := C.k) (c := C.c) (show x < fa.frame by omega) hx1; omega
    have e := par (.inr (.slot x)) ⟨by omega, hxF⟩ (by simp)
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
    word m₄.mem lo (jc + x - C.c) = O.get m₃.regs (RO.resR (x - d))
  /-- Every other word of the stack region is kept. -/
  words : ∀ q, q < N → (∀ x, C.k + C.c ≤ x → d ≤ x → x < d + n → q ≠ jc + x - C.c) →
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
    (hCL : LocsOk lo C.k C.c rv₀ m.mem (j + C.next fn) fa.frame act.frame)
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
    have hyN : j + C.next fn + y - C.c < N := by
      have := C.fw_slot fa y hy (by omega); omega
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
        O.get t.regs (O.preg x) = callerView lo (C.saves P s.fn) m.mem j (C.reg m.regs) x) ∧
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
  refine ⟨t, Leg.trans ⟨hrunA, hallA.mono fun x hx => ⟨j, Nat.le_refl _, by omega, hx.trans hM.sp⟩⟩
    L₃, hpc₃, hsp₃, hm₃.trans hm₂, by rw [hw₃, hw2, hw1], fun i hi => ?_,
    fun x hx => ?_, hB₃ symTab (runIs_regOk hs hrun hM.regOk)⟩
  · rw [hres₃ i (by omega), hk2 _ fun l _ => hL.resR_ne i _ (by omega) (by omega)]
    exact hv1 i hi
  · rw [hpreg₃ x hx]
    simp only [callerView]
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

/-- The case `ret`. The callee's return block runs, and then, back in the caller's call block, the
moves of the returned words into their locations. The machine state after them is related to a
state related to the Lin state after the return, up to the caller-saved locations that the call
destroys and does not define. -/
theorem Laws.sim_ret (hL : CO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P) :
    StepOkAt abi C P AP symTab lo N (C.flex P) cnt fun i => i = .ret := by
  intro oracle costModel s s' m cy fn f a j ins _ hM hi he hs
  subst he
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  cases hst : s.stack with
  | nil => simp [Lin.step, Lin.exec, hM.run, hM.hfn, hi, hst, Lin.Instr.memOk] at hs
  | cons act st =>
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_ret] at hsi
  simp only [retBlock, hL.leaf_eq] at hsi
  split at hsi
  · cases hsi
  rename_i rl hrl
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  obtain ⟨fa, args, fc, addr, hfa, hfc, haddr, hpc0, hcall, hra, hroomc⟩ := hM.caller hst
  obtain ⟨rv₀, hrv, hCL⟩ := hM.callerLocs hst hfa
  have hok := hC.sel.ok
  have hret := hL.fnOk_ret fn hok
  have hgt := hL.fw_lt_next fn
  have haddrOk : C.fnAddr addr := hM.syms fc (List.mem_of_getElem? hfc) addr haddr
  rw [hL.retOff, calleeFrame_eq hM.hfn, hL.raW_eq] at hra
  obtain ⟨m₃, L₃, hpc₃, hsp₃, hmem₃, hw₃, hres₃, hcv₃, hB₃⟩ :=
    hL.run_retBlock hO hE hl hil hM hok hC.fwf.1 hrl (by omega) hC.code
      (fun _ h => hL.ok_pc haddrOk (by rw [h, hra])) cy
  -- the caller's result moves, in its call block
  obtain ⟨bc, dc, hbc, hsic, hcodec, hsfc⟩ := block_at hl hsel hM.loaded hfa hfc haddr hcall
  obtain ⟨_, -, gf, hgf, hal, hdst⟩ := (hwf.2 act.fn fa hfa).2 _ (List.mem_of_getElem? hcall)
  rw [hM.hfn] at hgf
  cases hgf
  rw [hL.sel_call, hM.hfn] at hsic
  simp only [callBlock, ite_eq_left hal] at hsic
  split at hsic
  rotate_left
  · cases hsic
  rename_i rw _ hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsic
  obtain ⟨rfl, rfl⟩ := hsic
  obtain ⟨-, hc₂⟩ := seqAt_append hl hcodec
  have hOk₃ : O.Ok m₃ := hL.ok_pc haddrOk (by rw [hpc₃, hra])
  obtain ⟨m₄, hr₄, hs₄, hlen₄, hS₄, hsp₄, hslot₄, hq₄, hp₄⟩ := hL.res.run_retW (oracle := oracle) hO hE
    (List.mem_of_getElem? hfa) hsfc.ok (hL.fw_eq fa ▸ hroomc) hdst hret hrw (hmem₃ ▸ hM.region) hsp₃ (hL.ok_ret hM.ok haddrOk)
    (by rw [hw₃]; exact hM.halted) hOk₃
  dsimp only [CallOps.res] at hp₄ hslot₄ hlen₄
  obtain ⟨hrunS, hFS, hpcS, hallS⟩ := Ops.run_ops (oracle := oracle) hO hl hil
    (cy + ((rl ++ CO.restores 0 (min C.k fn.frame)).length +
      (CO.tail (C.lra fn) (frameW C.k C.c fn.frame)).length)) (by rw [hmem₃]; exact hc₂)
    (by rw [hpc₃, hra, UInt64.ofNat_add, UInt64.add_assoc]) (hmem₃ ▸ hM.wx) hs₄ hr₄
  have L := L₃.trans ⟨hrunS, hallS.mono fun x hx =>
    ⟨j + C.next fn, by omega, by omega, hx.trans hsp₃⟩⟩
  have hLT := ResOps.ret_locs (RO := CO.res) (args := args) hO hM.hfn hroomc
    (hL.kill_call _ _ _) hCL hres₃
    (fun x hx => (hcv₃ x hx).trans (hrv x hx).symm) hmem₃ ⟨hslot₄, hq₄, hp₄⟩
  simp only [Lin.exec, hst, Option.getD_some]
  obtain ⟨s'', hR'', hM''⟩ := matchAt_ret_kill hM hst hfa hfc haddr
    (by have := pc_lt hcall; omega) rfl
    ⟨by rw [hS₄.world, hw₃], hmem₃ ▸ hS₄.frame, hmem₃ ▸ hS₄.low, hS₄.region,
      hL.ok_ret hM.ok haddrOk,
      (by
      have e : fc.labelOff act.pc = fc.labelOff (act.pc - 1) + Asm.seqSize A
          (CO.callIs C.k C.c s.fn fn.frame args
            (RegAlloc.Live.callKeep (C.live.live P) P act.fn (act.pc - 1) s.fn act.dst args)
            (RegAlloc.Live.liveIn (C.live.live P) s.fn 0) ++ rw.map O.op) := by
        rw [← labelOff_succ fc hbc]; congr 1; omega
      rw [hpcS, e, Asm.seqSize_append]
      simp only [UInt64.ofNat_add, UInt64.add_assoc]),
      hsp₄.trans hsp₃, runIs_regOk hs₄ hr₄ hB₃⟩ hclob hpc0 hcall hLT
    (fun x hx _ => by
      have := Nat.min_le_left C.k fa.frame
      have := hL.fw_eq fa
      have : min C.k fa.frame ≤ frameW C.k C.c fa.frame := by unfold frameW; omega
      rw [hq₄ _ (by omega) fun x' h1 _ _ e => by omega, hmem₃])
    (fun i hi hiN => by
      rw [hq₄ _ hiN fun x h1 _ h3 e => by
        have := slot_lt_frameW (k := C.k) (c := C.c) (show x < fa.frame by omega) h1; have := hL.fw_eq fa; omega,
        hmem₃])
    (fun x hxk hs => by
      have hx : fa.frame ≤ x := Nat.le_of_not_lt fun h => by
        rw [hL.full P act.fn x hxk (by rw [calleeFrame_eq hfa]; exact h)] at hs; cases hs
      rw [hO.reg_get _ _ (by omega), hp₄ x (by omega), ite_eq_right (by omega), hcv₃ x hxk])
  refine ⟨_, m₄, L.run, Or.inl ⟨s'', hR'', fa, fc, addr, _, hM''⟩, fun h => absurd h (by
      have := List.length_pos_iff.2 (hL.tail_ne (C.lra fn) (frameW C.k C.c fn.frame)); omega),
    L.all.mono fun x ⟨i, h1, h2, h3⟩ => spBound_of_match hM h1 h2 h3, ?_⟩
  have := hL.cnt_ret s.fn s.pc fn rl act.dst hrl
  simp only [List.length_append] at this ⊢
  omega

end CallOps

end Millipede.Sel
