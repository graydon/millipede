module

public import Millipede.Target.SelCall

@[expose] public section

/-!
# Calls and returns under the standard C calling convention

Under the standard convention a caller passes the argument words in the platform's argument
registers and a callee keeps the preserved registers it writes. The caller's block is a parallel
move of the argument operands into the argument registers followed by the transfer, so it depends
on the callee only through the number of its argument and result words. The callee's entry
pushes a frame record, which holds the return address and the caller's frame pointer, allocates
the frame and stores each preserved register of its save set into its save word. Its return block
moves the returned words into the result registers, loads the save set back, frees the frame and
the record and returns.

`AbiOps` names the pieces an ISA builds these blocks from, and `AbiOps.Laws` says what each piece
does. The register, straight-line and result-move laws are those of `CallOps.Laws`. The transfer,
the entry and the return tail are stated per target as laws about the frame record, the save
words and the stack pointer. A function's save set is the list of register locations that a call
to it saves (`Conv.saves`), and under this convention the callee itself stores them, so a caller
saves nothing. `abiSaves` is the `Conv.saves` of this convention: the preserved locations of the
callee's frame that some instruction of the callee changes.

Results of more than `maxRet` words go through a buffer in the caller's frame whose address the
caller passes in `sretR`. On x64 and rv64 that register is the first argument register and the
argument words shift by one, and on arm64 it is `x8`.
-/

namespace Millipede.Sel

open Flat (Operand)

variable {A : Asm.Arch}

/-- The `Conv.saves` of the standard convention with `k` preserved locations: a call to `g` keeps
the caller's location `x` in save word `x` of `g`'s frame when `x` is a preserved location of
`g`'s frame that an instruction of `g` changes. -/
def abiSaves (k : Nat) (P : Lin.Prog) (g x : Nat) : Bool :=
  match P.funs[g]? with
  | some fn => RegAlloc.Live.saves (RegAlloc.retLen P) P k fn x && decide (x < fn.frame)
  | none => false

theorem abiSaves_lt {k : Nat} {P : Lin.Prog} {g x : Nat} (h : abiSaves k P g x = true) :
    x < min k (calleeFrame P g) := by
  unfold abiSaves at h
  cases hg : P.funs[g]? with
  | none => rw [hg] at h; cases h
  | some fn =>
    rw [hg] at h
    simp only [RegAlloc.Live.saves, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [calleeFrame_eq hg]; omega

/-- A register location that a call to `g` does not save is written by no instruction of `g`
other than the move of the location to itself, which selects to no code. -/
theorem abiSaves_spec {k : Nat} {P : Lin.Prog} {g x : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) (hx : x < k) (hxF : x < fn.frame) (h : abiSaves k P g x = false)
    {ins : Lin.Instr} (hi : ins ∈ fn.code) (hd : RegAlloc.Live.defs P ins x = true) :
    ins = .mov x (.slot x) := by
  unfold abiSaves at h
  rw [hg] at h
  have : RegAlloc.Live.saves (RegAlloc.retLen P) P k fn x = false := by
    simpa [hxF] using h
  exact RegAlloc.Live.saves_spec hx this hi hd

/-- The save set of function `g` under the convention `C`: the register locations a call to `g`
saves, in increasing order. -/
def saveList (C : Conv A) (P : Lin.Prog) (g : Nat) : List Nat :=
  (List.range C.k).filter (C.saves P g)

theorem mem_saveList {C : Conv A} {P : Lin.Prog} {g x : Nat} :
    x ∈ saveList C P g ↔ C.saves P g x = true := by
  simp only [saveList, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro h; have := C.saves_lt P g x h; omega

/-- The pieces of an ISA's call and return code under the standard convention, over the
operations `O`. -/
structure AbiOps (A : Asm.Arch) (O : Ops A) where
  /-- The register of argument word `i`, for `i < nArg`. -/
  argR : Nat → O.Reg
  /-- The number of argument registers a function may use. -/
  nArg : Nat
  /-- The register of returned word `i`, for `i < maxRet`. -/
  resR : Nat → O.Reg
  maxRet : Nat
  /-- The register that passes the address of the result buffer of a call returning more than
  `maxRet` words. -/
  sretR : O.Reg
  /-- Whether `sretR` is the first argument register, so that the argument words start at the
  second one when there is a result buffer. -/
  sretShift : Bool
  /-- Whether a function has a frame record. -/
  record : Lin.Prog → Nat → Bool := fun _ _ => true
  /-- The temporary of the parallel move of the arguments. -/
  tmpA : O.Reg
  /-- The temporary of the parallel moves of the returned words. -/
  tmpR : O.Reg
  /-- The transfer to function `g`. -/
  xfer : Nat → A.SInstr
  /-- The entry sequence of a frame of `W` words with or without a frame record, which saves the
  registers of the locations in the list. -/
  entry : Bool → Nat → List Nat → List A.SInstr
  /-- Restores the registers of the locations in the list, frees the running frame of `W` words
  and the frame record if there is one, and returns. -/
  tail : Bool → Nat → List Nat → List A.isa.Instr
  /-- Loads word `x` of the running frame into register `r`. -/
  ldF : Nat → O.Reg → List A.isa.Instr
  /-- Puts the address of word `x` of the running frame into register `r`. -/
  addrF : Nat → O.Reg → List A.isa.Instr
  /-- Sets up the addressing of the result stores into the locations from `d` on. -/
  resPre : Nat → List A.isa.Instr
  /-- Stores register `r` into the running frame's slot of location `x`, after `resPre d`. -/
  stR : Nat → Nat → O.Reg → List A.isa.Instr
  /-- The result stores into the locations from `d` on of the frame at word `j` are
  addressable. -/
  RBase : Nat → Nat → Nat → A.isa.Regs → Prop

namespace AbiOps

variable {O : Ops A} (AO : AbiOps A O) (k c : Nat)

/-- The index of the first argument register of a call whose callee returns `n` words. -/
def argBase (n : Nat) : Nat := if AO.maxRet < n && AO.sretShift then 1 else 0

/-- The moves of the argument operands `os` into the argument registers from `b` on, as one
parallel move through `tmpA`. -/
def argLd (b : Nat) (os : List Operand) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl AO.tmpA) (2 * os.length + 1)
    (Sel.retMoves AO.argR (O.place (k + c)) b os)).map (·.flatMap O.emit)

/-- The moves of the returned operands into the result registers, sequentialised through
`tmpR`. -/
def retLd (os : List Operand) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl AO.tmpR) (2 * os.length + 1)
    (Sel.retMoves AO.resR (O.place (k + c)) 0 os)).map (·.flatMap O.emit)

/-- The code of one move after a call into the locations from `d` on. -/
def emitW (d : Nat) : Place O.Reg × Place O.Reg → List A.isa.Instr
  | (.inl r, .inl r') => O.mv r r'
  | (.inr (.slot x), .inl r) => AO.stR d x r
  | _ => []

/-- The caller's moves of the `n` returned words into the locations from `d` on. -/
def retW (d n : Nat) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl AO.tmpR) (CallOps.resFuel n) (Sel.resMoves AO.resR (O.place (k + c)) d 0 n)).map
    fun l => AO.resPre d ++ l.flatMap (AO.emitW d)

/-- The caller's code of a call to `g` with the argument words `args` before the transfer: the
argument moves and, for a callee returning more than `maxRet` words, the address of the result
locations from `d` on in `sretR`. -/
def callOps (args : List Operand) (d n : Nat) (al : List A.isa.Instr) : List A.isa.Instr :=
  al ++ (if AO.maxRet < n then AO.addrF (d - c) AO.sretR else [])

/-- The block of a call to function `g`, whose code is `gf?`, with the argument words `args` and
the results going to the locations from `d` on. -/
def callBlock (g : Nat) (args : List Operand) (d : Nat) :
    Option Lin.Fn → Except String (List A.SInstr × List (String × List UInt8))
  | none => .error "select: call to a missing function"
  | some gf =>
    if args.length ≤ gf.frame ∧ argBase AO gf.ret.length + args.length ≤ AO.nArg then
      match AO.argLd k c (argBase AO gf.ret.length) args, AO.retW k c d gf.ret.length with
      | some al, some rw =>
        .ok ((AO.callOps c args d gf.ret.length al).map O.op ++ [AO.xfer g] ++ rw.map O.op, [])
      | _, _ => .error "select: no sequence for a parallel move of the arguments or results"
    else .error "select: more argument words than argument registers"

/-- The block of `ret` in function `g` of `P`, whose code is `fn`, under the convention `C`. -/
def retBlock (C : Conv A) (P : Lin.Prog) (g : Nat) (fn : Lin.Fn) :
    Except String (List A.SInstr × List (String × List UInt8)) :=
  match AO.retLd C.k C.c fn.ret with
  | none => .error "select: no sequence for the parallel move of the returned words"
  | some rl => .ok ((rl ++ AO.tail (AO.record P g) (frameW C.k C.c fn.frame) (saveList C P g)).map O.op, [])

/-- The laws of an ISA's call operations `AO` under the standard convention, for the selector
`D` of program `P`, the counts `cnt` and the convention `C`. -/
structure Laws (abi : Abi A.isa) (C : Conv A) (D : Selector A) (P : Lin.Prog)
    (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat) : Prop where
  sel_call : ∀ i pc fn g args d, D.instr P i pc fn (.call g args d) =
    AO.callBlock C.k C.c g args d P.funs[g]?
  sel_ret : ∀ i pc fn, P.funs[i]? = some fn → D.instr P i pc fn .ret = AO.retBlock C P i fn
  sel_entry : ∀ g fn, P.funs[g]? = some fn →
    D.entry fn = AO.entry (AO.record P g) (frameW C.k C.c fn.frame) (saveList C P g)
  cnt_call : ∀ i pc fn g args d gf al, P.funs[g]? = some gf →
    AO.argLd C.k C.c (argBase AO gf.ret.length) args = some al →
    (AO.callOps C.c args d gf.ret.length al).length + 1 +
      (AO.entry (AO.record P g) (frameW C.k C.c gf.frame) (saveList C P g)).length ≤
      cnt i pc fn (.call g args d)
  cnt_ret : ∀ i pc fn rl d, P.funs[i]? = some fn → AO.retLd C.k C.c fn.ret = some rl →
    (rl ++ AO.tail (AO.record P i) (frameW C.k C.c fn.frame) (saveList C P i)).length +
      ((AO.resPre d).length + CallOps.resFuel fn.ret.length) ≤ cnt i pc fn .ret
  retOff : ∀ i pc g args d gf al, P.funs[g]? = some gf →
    AO.argLd C.k C.c (argBase AO gf.ret.length) args = some al →
    C.retOff P i pc g args d =
      Asm.seqSize A ((AO.callOps C.c args d gf.ret.length al).map O.op ++ [AO.xfer g])
  /-- The convention saves what the callee writes. -/
  saves : C.saves = abiSaves C.k
  /-- Frames, alignment and the clobber set of a call. -/
  phi_next : ∀ F, C.φ.frame F = 8 * C.next F
  ok_call : ∀ {a ag : UInt64} {lo j F : Nat}, C.ok a lo j → C.fnAddr ag → C.next F ≤ j →
    C.ok ag lo (j - C.next F)
  ok_ret : ∀ {a addr : UInt64} {lo j F : Nat}, C.ok a lo j → C.fnAddr addr →
    C.ok addr lo (j + C.next F)
  ok_pc : ∀ {t : MState A.isa.Regs} {addr : UInt64} {fc : Asm.Fn A} {l : Nat} {b : List A.SInstr},
    C.fnAddr addr → A.isa.pc t.regs = addr + UInt64.ofNat (fc.labelOff l + Asm.seqSize A b) →
    O.Ok t
  kill_call : ∀ g args d x, C.k ≤ x → x < C.k + C.c → C.kill (.call g args d) x = true
  fnOk_ret : ∀ fn, D.fnOk fn = true → fn.ret.length ≤ AO.maxRet
  /-- Argument registers. The caller-saved locations start with the argument registers, so that
  parameter `i` pinned to location `k + i` costs no move. -/
  nArg_le : AO.nArg ≤ C.c
  argR_loc : ∀ i, i < AO.nArg → O.preg (C.k + i) = AO.argR i
  sretR_shift : AO.sretShift = true → AO.sretR = AO.argR 0
  sretR_ne : AO.sretShift = false → ∀ x, x < C.k + C.c → O.preg x ≠ AO.sretR
  /-- Registers. -/
  tmpA_ld : O.ldOk AO.tmpA
  tmpA_ne : ∀ x, x < C.k + C.c → O.preg x ≠ AO.tmpA
  tmpR_ld : O.ldOk AO.tmpR
  tmpR_st : O.stOk AO.tmpR
  tmpR_ne : ∀ x, x < C.k + C.c → O.preg x ≠ AO.tmpR
  resR_ld : ∀ i, i < AO.maxRet → O.ldOk (AO.resR i)
  resR_st : ∀ i, i < AO.maxRet → O.stOk (AO.resR i)
  resR_inj : ∀ i i', i < AO.maxRet → i' < AO.maxRet → AO.resR i = AO.resR i' → i = i'
  resR_tmp : ∀ i, i < AO.maxRet → AO.resR i ≠ AO.tmpR
  resR_ne : ∀ i x, i < AO.maxRet → x < C.k → AO.resR i ≠ O.preg x
  preg_st : ∀ x, x < C.k → O.stOk (O.preg x)
  /-- Every piece of straight-line code falls through and keeps the stack pointer. -/
  straight_ldF : ∀ ω x r, O.ldOk r → ∀ i ∈ AO.ldF x r, StraightC C abi ω i
  straight_addrF : ∀ ω x r, ∀ i ∈ AO.addrF x r, StraightC C abi ω i
  straight_resPre : ∀ ω d, ∀ i ∈ AO.resPre d, StraightC C abi ω i
  straight_stR : ∀ ω d x r, O.stOk r → ∀ i ∈ AO.stR d x r, StraightC C abi ω i
  /-- A move after a call is one instruction. -/
  len_mv : ∀ d r, (O.mv d r).length ≤ 1
  len_stR : ∀ d x r, (AO.stR d x r).length ≤ 1
  /-- The running frame. -/
  run_ldF : ∀ {ω lo N j x r} {a : UInt64} {fn : Lin.Fn} {t : MState A.isa.Regs}, D.fnOk fn = true →
    x < fn.frame → A.isa.sp t.regs = wa lo j → C.ok a lo j → j + x < N → Region t.mem lo N →
    t.world.halted = false → O.Ok t → O.ldOk r →
    ∃ t', runIs abi ω (AO.ldF x r) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs r = word t.mem lo (j + x) ∧
      ∀ r', r' ≠ r → O.get t'.regs r' = O.get t.regs r'
  run_ldI : ∀ {ω r w} {t : MState A.isa.Regs}, O.ldOk r → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi ω (O.ld r (.imm w)) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs r = w ∧
      ∀ r', r' ≠ r → O.get t'.regs r' = O.get t.regs r'
  rbase_keep : ∀ {lo jc d} {t t' : A.isa.Regs}, AO.RBase lo jc d t → A.isa.sp t' = A.isa.sp t →
    (∀ r, r ≠ AO.tmpR → (∀ x, x < C.k + C.c → O.preg x ≠ r) → O.get t' r = O.get t r) →
    AO.RBase lo jc d t'
  run_resPre : ∀ {ω lo N jc d} {a : UInt64} {fa : Lin.Fn} {t : MState A.isa.Regs}, fa ∈ P.funs →
    D.fnOk fa = true → A.isa.sp t.regs = wa lo jc → C.ok a lo jc → jc + frameW C.k C.c fa.frame ≤ N →
    Region t.mem lo N → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi ω (AO.resPre d) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ AO.RBase lo jc d t'.regs ∧
      (∀ i, i < AO.maxRet → O.get t'.regs (AO.resR i) = O.get t.regs (AO.resR i)) ∧
      ∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)
  run_stR : ∀ {ω lo N jc d x r} {fa : Lin.Fn} {t : MState A.isa.Regs}, fa ∈ P.funs →
    D.fnOk fa = true → AO.RBase lo jc d t.regs → A.isa.sp t.regs = wa lo jc → C.k + C.c ≤ x →
    d ≤ x → x < d + AO.maxRet → x < fa.frame → jc + frameW C.k C.c fa.frame ≤ N →
    Region t.mem lo N → t.world.halted = false → O.Ok t → O.stOk r →
    ∃ t', runIs abi ω (AO.stR d x r) t = some t' ∧ t'.world = t.world ∧
      Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧ Region t'.mem lo N ∧
      (∀ q, q < N → word t'.mem lo q =
        if q = jc + x - C.c then O.get t.regs r else word t.mem lo q) ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ AO.RBase lo jc d t'.regs ∧
      ∀ r', O.get t'.regs r' = O.get t.regs r'
  /-- The transfer to callee `g` and its entry, as one machine run. From the transfer at `p`
  with the stack pointer at the caller's frame `j' + next F`, the machine reaches the end of the
  callee's entry with the stack pointer at the callee's frame `j'`, the return address in word
  `j' + frameW F`, the register of each location of the save set in its save word and every
  register location unchanged. Only the callee's frame and its record are written. -/
  run_call : ∀ {ω lo N j' F g cy} {ag p : UInt64} {σ : String → Option UInt64}
      {ρ ρ' : Asm.Ref → Option UInt64} {t : MState A.isa.Regs},
    SeqAt t.mem ρ p [AO.xfer g] → ρ (.sym (fnSym g)) = some ag →
    SeqAt t.mem ρ' ag (AO.entry (AO.record P g) (frameW C.k C.c F) (saveList C P g)) →
    (∀ s, ρ' (.sym s) = σ s) → A.isa.pc t.regs = p → C.fnAddr ag → C.ok ag lo j' →
    A.isa.sp t.regs = wa lo (j' + C.next F) → calleeFrame P g = F → j' + C.next F ≤ N →
    Region t.mem lo N → t.mem.WxorX → t.world.halted = false → O.Ok t → C.regOk σ t.regs →
    ∃ t', Leg abi ω (SpFrom lo N j') t cy
        (1 + (AO.entry (AO.record P g) (frameW C.k C.c F) (saveList C P g)).length) t' ∧
      A.isa.pc t'.regs = ag + UInt64.ofNat
        (Asm.seqSize A (AO.entry (AO.record P g) (frameW C.k C.c F) (saveList C P g))) ∧
      A.isa.sp t'.regs = wa lo j' ∧
      word t'.mem lo (j' + frameW C.k C.c F) = p + UInt64.ofNat (Asm.seqSize A [AO.xfer g]) ∧
      (∀ x, C.saves P g x = true → word t'.mem lo (j' + x) = O.get t.regs (O.preg x)) ∧
      t'.world = t.world ∧ Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧
      (∀ q, q < N → (q < j' ∨ j' + C.next F ≤ q) → word t'.mem lo q = word t.mem lo q) ∧
      (∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)) ∧
      C.regOk σ t'.regs
  tail_ne : ∀ r W ss, AO.tail r W ss ≠ []
  /-- The return tail of function `g` restores the registers of its save set from their save
  words, frees the frame and the record and reaches the return address `ra`, keeping the result
  registers and every other preserved register. -/
  run_tail : ∀ {ω lo N j g cy} {ra : UInt64} {fn : Lin.Fn} {code : List UInt8}
      {t : MState A.isa.Regs} {a : UInt64}, P.funs[g]? = some fn → D.fnOk fn = true →
    A.isa.sp t.regs = wa lo j → C.ok a lo j → j + C.next fn.frame ≤ N →
    word t.mem lo (j + frameW C.k C.c fn.frame) = ra →
    Asm.encodeAll A.isa (AO.tail (AO.record P g) (frameW C.k C.c fn.frame) (saveList C P g)) =
      some code →
    t.mem.CodeAt (A.isa.pc t.regs) code → t.mem.WxorX → Region t.mem lo N →
    t.world.halted = false → O.Ok t → (∀ t' : MState A.isa.Regs, A.isa.pc t'.regs = ra → O.Ok t') →
    ∃ t', Leg abi ω (SpFrom lo N j) t cy
        (AO.tail (AO.record P g) (frameW C.k C.c fn.frame) (saveList C P g)).length t' ∧
      A.isa.pc t'.regs = ra ∧ A.isa.sp t'.regs = wa lo (j + C.next fn.frame) ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧
      (∀ i, i < AO.maxRet → O.get t'.regs (AO.resR i) = O.get t.regs (AO.resR i)) ∧
      (∀ y, y < C.k → O.get t'.regs (O.preg y) =
        if C.saves P g y then word t.mem lo (j + y) else O.get t.regs (O.preg y)) ∧
      ∀ σ, C.regOk σ t.regs → C.regOk σ t'.regs

section Run
variable {AO : AbiOps A O} {abi : Abi A.isa} {C : Conv A} {D : Selector A} {P : Lin.Prog}
  {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat} {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat}
  {AP : Asm.Prog A} {σ : String → Option UInt64} {lo N : Nat}

/-- The argument moves of a call put argument word `i` into argument register `b + i` by one
parallel move and change no other register but `tmpA`. -/
theorem Laws.run_argLd (hL : AO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {ω : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP σ lo N s m fn f a j) (hok : D.fnOk fn = true) {b : Nat}
    {args : List Operand} (hbelow : Lin.OpsBelow args fn.frame) (hn : b + args.length ≤ AO.nArg)
    {al : List A.isa.Instr} (hal : AO.argLd C.k C.c b args = some al) :
    ∃ t', runIs abi ω al m = some t' ∧ (∀ i ∈ al, StraightC C abi ω i) ∧ t'.mem = m.mem ∧
      t'.world = m.world ∧ A.isa.sp t'.regs = A.isa.sp m.regs ∧ O.Ok t' ∧
      (∀ r, (∀ q, q < args.length → r ≠ AO.argR (b + q)) → r ≠ AO.tmpA →
        O.get t'.regs r = O.get m.regs r) ∧
      ∀ q, q < args.length →
        O.get t'.regs (AO.argR (b + q)) = (args.map (Operand.eval s.frame)).getD q 0 := by
  have hc := hL.nArg_le
  have hloc : ∀ i, i < args.length → AO.argR (b + i) = O.preg (C.k + (b + i)) := fun i hi =>
    (hL.argR_loc _ (by omega)).symm
  exact run_ldMoves hO hE hM hok hbelow
    (fun i hi => by rw [hloc i hi]; exact hO.ld_preg _ (by omega))
    (fun i i' hi hi' he => by
      rw [hloc i hi, hloc i' hi'] at he
      have := hO.preg_inj _ _ (by omega) (by omega) he; omega)
    (fun i hi => by rw [hloc i hi]; exact hL.tmpA_ne _ (by omega)) hL.tmpA_ld hal

end Run

/-- The case `call g args d` under the standard convention: from the laws, the call block and the
callee's entry run from a related state to the callee's first label, related to the Lin state
after the call up to the locations dead at the callee's entry. The callee's entry live set lies
in the argument locations (`RegAlloc.Live.entryIn`), so the caller keeps every location. -/
def Laws.simCall.Statement : Prop :=
  ∀ {O : Ops A} (AO : AbiOps A O) (abi : Abi A.isa) (C : Conv A) (D : Selector A)
    (P : Lin.Prog) (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat)
    (cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat) (AP : Asm.Prog A) (σ : String → Option UInt64)
    (lo N : Nat) (asm : Asm.Assembler A),
    AO.Laws abi C D P cnt → O.Laws abi C D cnt' → O.ExtLaws abi C D cnt' → asm.Laws →
    A.isa.Laws → select D P = .ok AP → P.Wf → P.stackBytes C.φ ≤ 8 * N →
    RegAlloc.Live.entryIn C.k AO.nArg (RegAlloc.Live.of P) = true →
    StepOkAt abi C P AP σ lo N (RegAlloc.Live.flex P) cnt fun i => ∃ g args d, i = .call g args d

/-- The case `ret` under the standard convention: from the laws, the return block and the
caller's moves of the returned words run from a related state to a state related to the Lin
state after the return, up to the caller-saved locations the call destroys. -/
def Laws.simRet.Statement : Prop :=
  ∀ {O : Ops A} (AO : AbiOps A O) (abi : Abi A.isa) (C : Conv A) (D : Selector A)
    (P : Lin.Prog) (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat)
    (cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat) (AP : Asm.Prog A) (σ : String → Option UInt64)
    (lo N : Nat) (asm : Asm.Assembler A),
    AO.Laws abi C D P cnt → O.Laws abi C D cnt' → O.ExtLaws abi C D cnt' → asm.Laws →
    A.isa.Laws → select D P = .ok AP → P.Wf → ClobOk C P →
    StepOkAt abi C P AP σ lo N (RegAlloc.Live.flex P) cnt fun i => i = .ret

end AbiOps

end Millipede.Sel
