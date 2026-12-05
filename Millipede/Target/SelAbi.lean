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
does. The moves of the returned words after a call are built as under `CallOps` and obey the same
laws, `ResOps.Laws`. The transfer, the entry and the return tail are stated per target as laws about
the frame record, the save words and the stack pointer. A function's save set is the list of
register locations that a call to it saves (`Conv.saves`), and under this convention the callee
itself stores them, so a caller saves nothing. `abiSaves` is the `Conv.saves` of this convention:
the preserved locations of the callee's frame that some instruction of the callee changes.

`AbiOps.OwnLaws` says where the transfer, the entry and the return tail run. Given it, the call
case `Laws.sim_call` and the return case `Laws.sim_ret` also prove that every state of their legs
lies in the code of the program's own functions, which the cases of an ISA state when `own` is set.

Results of more than `maxRet` words go through a buffer in the caller's frame whose address the
caller passes in `sretR`. On x64 and rv64 that register is the first argument register, so the
callee's parameters start at the second argument location, and on arm64 it is `x8`.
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

/-- A call to `g` saves each register location that an instruction of `g` writes, unless the
instruction moves the location to itself, so a convention whose save set is `abiSaves` meets
`Ops.Laws.defs_saves`. -/
theorem abiSaves_defs {k : Nat} {P : Lin.Prog} {g x : Nat} {fn : Lin.Fn} {ins : Lin.Instr}
    (hg : P.funs[g]? = some fn) (hi : ins ∈ fn.code) (hd : RegAlloc.Live.defs P ins x = true)
    (hx : x < k) (hxF : x < fn.frame) (hne : ins ≠ .mov x (.slot x)) : abiSaves k P g x = true := by
  cases h : abiSaves k P g x
  · exact absurd (abiSaves_spec hg hx hxF h hi hd) hne
  · rfl

/-- The save set of function `g` under the convention `C`: the register locations a call to `g`
saves, in increasing order. -/
def saveList (C : Conv A) (P : Lin.Prog) (g : Nat) : List Nat :=
  (List.range C.k).filter (C.saves P g)

theorem mem_saveList {C : Conv A} {P : Lin.Prog} {g x : Nat} :
    x ∈ saveList C P g ↔ C.saves P g x = true := by
  simp only [saveList, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro h; have := C.saves_lt P g x h; omega

/-- The moves of `retMoves` whose register index `ent` keeps: operand `l` of `os` into register
`res (i + l)` when `ent (i + l)` holds. -/
def keepMoves {R : Type} (ent : Nat → Bool) (res : Nat → R) (pl : Operand → Place R) :
    Nat → List Operand → List (Place R × Place R)
  | _, [] => []
  | i, o :: os => if ent i then (.inl (res i), pl o) :: keepMoves ent res pl (i + 1) os
    else keepMoves ent res pl (i + 1) os

theorem keepMoves_sublist {R : Type} (ent : Nat → Bool) (res : Nat → R) (pl : Operand → Place R) :
    ∀ (i : Nat) (os : List Operand), (keepMoves ent res pl i os).Sublist (retMoves res pl i os)
  | _, [] => by simp [keepMoves, retMoves]
  | i, _ :: os => by
    unfold keepMoves retMoves
    split
    · exact (keepMoves_sublist ent res pl (i + 1) os).cons_cons _
    · exact (keepMoves_sublist ent res pl (i + 1) os).cons _

theorem mem_keepMoves {R : Type} {ent : Nat → Bool} {res : Nat → R} {pl : Operand → Place R} :
    ∀ (i : Nat) (os : List Operand) (l : Nat), l < os.length → ent (i + l) = true →
      (.inl (res (i + l)), pl (os[l]?.getD (.imm 0))) ∈ keepMoves ent res pl i os
  | _, [], _, h, _ => by simp at h
  | i, _ :: os, 0, _, h => by simp only [Nat.add_zero] at h; simp [keepMoves, h]
  | i, _ :: os, l + 1, hl, h => by
    have := mem_keepMoves (ent := ent) (res := res) (pl := pl) (i + 1) os l
      (by simp at hl; omega) (by rw [show i + 1 + l = i + (l + 1) by omega]; exact h)
    rw [show i + 1 + l = i + (l + 1) by omega] at this
    unfold keepMoves
    split <;> simp [this]

/-- The save set of function `fn` of `P` under the standard convention with `k` preserved
locations: the preserved locations of its frame that its code changes, in increasing order. -/
def abiSaveList (k : Nat) (P : Lin.Prog) (fn : Lin.Fn) : List Nat :=
  (List.range k).filter fun x => RegAlloc.Live.saves (RegAlloc.retLen P) P k fn x && decide (x < fn.frame)

theorem abiSaveList_length_le (k : Nat) (P : Lin.Prog) (fn : Lin.Fn) :
    (abiSaveList k P fn).length ≤ min k fn.frame := by
  unfold abiSaveList
  generalize RegAlloc.Live.saves (RegAlloc.retLen P) P k fn = p
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : n < fn.frame <;> cases hp : p n <;> simp [List.filter, h, hp] <;> omega

/-- Under a convention whose save set is `abiSaves`, the save list of a function is its
`abiSaveList`. -/
theorem saveList_of_saves {C : Conv A} (hs : C.saves = abiSaves C.k) {P : Lin.Prog} {g : Nat}
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) : saveList C P g = abiSaveList C.k P fn := by
  simp only [saveList, abiSaveList, hs]
  congr 1; funext x; simp [abiSaves, hg]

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
  /-- Whether function `g` has a frame record, which holds its return address. -/
  record : Lin.Prog → Nat → Bool := fun _ _ => true
  /-- The temporary of the parallel move of the arguments. -/
  tmpA : O.Reg
  /-- The temporary of the parallel moves of the returned words. -/
  tmpR : O.Reg
  /-- The transfer to function `g`. -/
  xfer : Nat → A.SInstr
  /-- The entry sequence of a frame of `W` words with or without a frame record, which saves the
  register of each location `x` in the list into frame word `sb + x`. -/
  entry : Bool → Nat → Nat → List Nat → List A.SInstr
  /-- Restores the register of each location `x` in the list from frame word `sb + x`, frees the
  running frame of `W` words and the frame record if there is one, and returns. -/
  tail : Bool → Nat → Nat → List Nat → List A.isa.Instr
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

/-- The moves of the argument operands `os` into the argument registers from `b` on, as one
parallel move through `tmpA`. The move into argument register `i` is made only when the callee
reads location `k + i` at its entry, `ent (k + i)`. -/
def argLd (b : Nat) (ent : Nat → Bool) (os : List Operand) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl AO.tmpA) (2 * os.length + 1)
    (keepMoves (fun i => ent (k + i)) AO.argR (O.place (k + c)) b os)).map (·.flatMap O.emit)

/-- The moves of the returned operands into the result registers, sequentialised through
`tmpR`. -/
def retLd (os : List Operand) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl AO.tmpR) (2 * os.length + 1)
    (Sel.retMoves AO.resR (O.place (k + c)) 0 os)).map (·.flatMap O.emit)

/-- The result-move pieces of `AO`. -/
def res : ResOps A O :=
  { resR := AO.resR, maxRet := AO.maxRet, tmpR := AO.tmpR, resPre := AO.resPre, stR := AO.stR,
    RBase := AO.RBase }

/-- The caller's code of a call before the transfer: the argument moves `al` and, for a callee
returning more than `maxRet` words, the address of the result locations from `d` on in `sretR`. -/
def callOps (d n : Nat) (al : List A.isa.Instr) : List A.isa.Instr :=
  al ++ (if AO.maxRet < n then AO.addrF (d - c) AO.sretR else [])

/-- The block of a call to function `g`, whose code is `gf?` and whose entry reads the locations
`ent`, with the argument words `args` and the results going to the locations from `d` on.
Argument word `x` goes to the callee's location `x`, so the words from `k` on go into the
argument registers. The words below `k` and the words the callee does not read at its entry are
not moved. -/
def callBlock (g : Nat) (args : List Operand) (d : Nat) (ent : Nat → Bool) :
    Option Lin.Fn → Except String (List A.SInstr × List (String × List UInt8))
  | none => .error "select: call to a missing function"
  | some gf =>
    if args.length ≤ gf.frame ∧ args.length ≤ k + AO.nArg then
      match AO.argLd k c 0 ent (args.drop k), AO.res.retW k c d gf.ret.length with
      | some al, some rw =>
        .ok ((AO.callOps c d gf.ret.length al).map O.op ++ [AO.xfer g] ++ rw.map O.op, [])
      | _, _ => .error "select: no sequence for a parallel move of the arguments or results"
    else .error "select: more argument words than argument registers"

/-- The block of `ret` in function `g` of `P`, whose code is `fn`, under the convention `C`. -/
def retBlock (C : Conv A) (P : Lin.Prog) (g : Nat) (fn : Lin.Fn) :
    Except String (List A.SInstr × List (String × List UInt8)) :=
  match AO.retLd C.k C.c fn.ret with
  | none => .error "select: no sequence for the parallel move of the returned words"
  | some rl => .ok ((rl ++ AO.tail (AO.record P g) (C.fw fn) (C.saveB fn) (saveList C P g)).map O.op, [])

/-- The laws of an ISA's call operations `AO` under the standard convention, for the selector
`D` of program `P`, the counts `cnt` and the convention `C`. -/
structure Laws (abi : Abi A.isa) (C : Conv A) (D : Selector A) (P : Lin.Prog)
    (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat) : Prop where
  sel_call : ∀ i pc fn g args d, D.instr P i pc fn (.call g args d) =
    AO.callBlock C.k C.c g args d (RegAlloc.Live.liveIn (C.live.live P) g 0) P.funs[g]?
  sel_ret : ∀ i pc fn, P.funs[i]? = some fn → D.instr P i pc fn .ret = AO.retBlock C P i fn
  /-- The entry of a function with code. A function with no code is never entered by a call
  that the selected code makes. -/
  sel_entry : ∀ g fn, P.funs[g]? = some fn → fn.code ≠ [] →
    D.entry fn = AO.entry (AO.record P g) (C.fw fn) (C.saveB fn) (saveList C P g)
  cnt_call : ∀ i pc fn g args d gf al, P.funs[g]? = some gf →
    AO.argLd C.k C.c 0 (RegAlloc.Live.liveIn (C.live.live P) g 0) (args.drop C.k) = some al →
    (AO.callOps C.c d gf.ret.length al).length + 1 +
      (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)).length ≤
      cnt i pc fn (.call g args d)
  cnt_ret : ∀ i pc fn rl d, P.funs[i]? = some fn → AO.retLd C.k C.c fn.ret = some rl →
    (rl ++ AO.tail (AO.record P i) (C.fw fn) (C.saveB fn) (saveList C P i)).length +
      ((AO.resPre d).length + CallOps.resFuel fn.ret.length) ≤ cnt i pc fn .ret
  retOff : ∀ i pc g args d gf al, P.funs[g]? = some gf →
    AO.argLd C.k C.c 0 (RegAlloc.Live.liveIn (C.live.live P) g 0) (args.drop C.k) = some al →
    C.retOff P i pc g args d =
      Asm.seqSize A ((AO.callOps C.c d gf.ret.length al).map O.op ++ [AO.xfer g])
  /-- The convention saves what the callee writes. -/
  saves : C.saves = abiSaves C.k
  /-- Every frame keeps a word for the return address. -/
  fw_lt_next : ∀ fn, C.fw fn < C.next fn := by intro fn; exact Millipede.Sel.Conv.fw_lt_next _ (fn := fn) rfl
  /-- Frames, alignment and the clobber set of a call. -/
  ok_call : ∀ {a ag : UInt64} {lo j : Nat} {fn : Lin.Fn}, C.ok a lo j → C.fnAddr ag → C.next fn ≤ j →
    C.ok ag lo (j - C.next fn)
  ok_ret : ∀ {a addr : UInt64} {lo j : Nat} {fn : Lin.Fn}, C.ok a lo j → C.fnAddr addr →
    C.ok addr lo (j + C.next fn)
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
  /-- The moves of the returned words after a call. -/
  res : AO.res.Laws abi C D P
  /-- Registers. -/
  tmpA_ld : O.ldOk AO.tmpA
  tmpA_ne : ∀ x, x < C.k + C.c → O.preg x ≠ AO.tmpA
  preg_st : ∀ x, x < C.k → O.stOk (O.preg x)
  /-- Every piece of straight-line code falls through and keeps the stack pointer. -/
  straight_ldF : ∀ oracle x r, O.ldOk r → ∀ i ∈ AO.ldF x r, StraightC C abi oracle i
  straight_addrF : ∀ oracle x r, O.ldOk r → ∀ i ∈ AO.addrF x r, StraightC C abi oracle i
  /-- The running frame. -/
  run_ldF : ∀ {oracle lo N j x r} {a : UInt64} {fn : Lin.Fn} {t : MState A.isa.Regs}, D.fnOk fn = true →
    x < fn.frame → A.isa.sp t.regs = wa lo j → C.ok a lo j → j + x < N → Region t.mem lo N →
    t.world.halted = false → O.Ok t → O.ldOk r →
    ∃ t', runIs abi oracle (AO.ldF x r) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs r = word t.mem lo (j + x) ∧
      ∀ r', r' ≠ r → O.get t'.regs r' = O.get t.regs r'
  run_ldI : ∀ {oracle r w} {t : MState A.isa.Regs}, O.ldOk r → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (O.ld r (.imm w)) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs r = w ∧
      ∀ r', r' ≠ r → O.get t'.regs r' = O.get t.regs r'
  /-- The transfer instruction has the convention's transfer length. -/
  xfer_len : ∀ g, Asm.seqSize A [AO.xfer g] = C.xferLen
  /-- The transfer instruction takes at least one byte, so its address lies within its block. -/
  xfer_pos : 0 < C.xferLen
  /-- The transfer to callee `g` and its entry, as one machine run. From the transfer at `p`
  with the stack pointer at the caller's frame `j' + next F`, the machine reaches the end of the
  callee's entry with the stack pointer at the callee's frame `j'`, the return address in word
  `j' + raW F`, the register of each location of the save set in its save word and every
  register location unchanged. Only the callee's frame and its record are written. -/
  xfer_sym : ∀ {m : Memory} {refAddr : Asm.Ref → Option UInt64} {p : UInt64} {g : Nat},
    SeqAt m refAddr p [AO.xfer g] → ∃ ag, refAddr (.sym (fnSym g)) = some ag
  run_call : ∀ {oracle lo N j' g cy} {gf : Lin.Fn} {ag p : UInt64} {symTab : String → Option UInt64}
      {refAddr refAddr' : Asm.Ref → Option UInt64} {t : MState A.isa.Regs},
    SeqAt t.mem refAddr p [AO.xfer g] → refAddr (.sym (fnSym g)) = some ag →
    SeqAt t.mem refAddr' ag (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)) →
    (∀ s, refAddr' (.sym s) = symTab s) → A.isa.pc t.regs = p → C.fnAddr ag → C.ok ag lo j' →
    A.isa.sp t.regs = wa lo (j' + C.next gf) → P.funs[g]? = some gf → D.fnOk gf = true →
    j' + C.next gf ≤ N →
    Region t.mem lo N → t.mem.WxorX → t.world.halted = false → O.Ok t → C.regOk symTab t.regs →
    ∃ t', Leg abi oracle (SpFrom lo N j') t cy
        (1 + (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)).length) t' ∧
      A.isa.callAt t = some ag ∧
      (∀ k, 0 < k → k < 1 + (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)).length →
        ∀ u, (M abi).run oracle (t, cy) k = some u → NoCall u.1) ∧
      A.isa.pc t'.regs = ag + UInt64.ofNat
        (Asm.seqSize A (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g))) ∧
      A.isa.sp t'.regs = wa lo j' ∧
      (if C.lra gf then C.ra t'.regs else word t'.mem lo (j' + C.raW gf)) =
        p + UInt64.ofNat (Asm.seqSize A [AO.xfer g]) ∧
      (∀ x, C.saves P g x = true → word t'.mem lo (j' + C.saveB gf + x) = O.get t.regs (O.preg x)) ∧
      t'.world = t.world ∧ Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧
      (∀ q, q < N → (q < j' ∨ j' + C.next gf ≤ q) → word t'.mem lo q = word t.mem lo q) ∧
      (∀ q, j' + C.off gf ≤ q → q < j' + C.off gf + gf.dataW → word t'.mem lo q = word t.mem lo q) ∧
      (∀ y, y < C.k + C.c → O.get t'.regs (O.preg y) = O.get t.regs (O.preg y)) ∧
      C.regOk symTab t'.regs
  tail_ne : ∀ r W sb ss, AO.tail r W sb ss ≠ []
  /-- The return tail of function `g` restores the registers of its save set from their save
  words, frees the frame and the record and reaches the return address `ra`, keeping the result
  registers and every other preserved register, and restores what `tailOut` says. -/
  run_tail : ∀ {oracle lo N j g cy} {ra : UInt64} {fn : Lin.Fn} {code : List UInt8}
      {t : MState A.isa.Regs} {a : UInt64}, P.funs[g]? = some fn → D.fnOk fn = true →
    A.isa.sp t.regs = wa lo j → C.ok a lo j → j + C.next fn ≤ N →
    (if C.lra fn then C.ra t.regs else word t.mem lo (j + C.raW fn)) = ra →
    Asm.encodeAll A.isa (AO.tail (AO.record P g) (C.fw fn) (C.saveB fn) (saveList C P g)) =
      some code →
    t.mem.CodeAt (A.isa.pc t.regs) code → t.mem.WxorX → Region t.mem lo N →
    t.world.halted = false → O.Ok t → (∀ t' : MState A.isa.Regs, A.isa.pc t'.regs = ra → O.Ok t') →
    ∃ t', LegE abi oracle (SpFrom lo N j) NoCall t cy
        (AO.tail (AO.record P g) (C.fw fn) (C.saveB fn) (saveList C P g)).length t' ∧
      A.isa.pc t'.regs = ra ∧ A.isa.sp t'.regs = wa lo (j + C.next fn) ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧
      (∀ i, i < AO.maxRet → O.get t'.regs (AO.resR i) = O.get t.regs (AO.resR i)) ∧
      (∀ y, y < C.k → O.get t'.regs (O.preg y) =
        if C.saves P g y then word t.mem lo (j + C.saveB fn + y) else O.get t.regs (O.preg y)) ∧
      C.tailOut lo t.mem j fn t'.regs ∧
      ∀ symTab, C.regOk symTab t.regs → C.regOk symTab t'.regs

/-- Where the transfer and the return tail run, which places the states of a call's and a
return's legs at call sites of the program. After the transfer, every state before the end of the
entry is within the callee's entry, and every state of the return tail before its end is within the
tail's code. These laws are proved for x64, whose cases say that every leg runs own code. -/
structure OwnLaws (abi : Abi A.isa) (C : Conv A) (D : Selector A) (P : Lin.Prog) : Prop where
  /-- Under the hypotheses of `Laws.run_call`, the states after the transfer and before the end of
  the entry lie within the entry's code at the callee's address. -/
  call_in : ∀ {oracle lo N j' g cy} {gf : Lin.Fn} {ag p : UInt64} {symTab : String → Option UInt64}
      {refAddr refAddr' : Asm.Ref → Option UInt64} {t : MState A.isa.Regs},
    SeqAt t.mem refAddr p [AO.xfer g] → refAddr (.sym (fnSym g)) = some ag →
    SeqAt t.mem refAddr' ag (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)) →
    (∀ s, refAddr' (.sym s) = symTab s) → A.isa.pc t.regs = p → C.fnAddr ag → C.ok ag lo j' →
    A.isa.sp t.regs = wa lo (j' + C.next gf) → P.funs[g]? = some gf → D.fnOk gf = true →
    j' + C.next gf ≤ N →
    Region t.mem lo N → t.mem.WxorX → t.world.halted = false → O.Ok t → C.regOk symTab t.regs →
    ∀ k, 0 < k → k < 1 + (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)).length →
      ∀ u, (M abi).run oracle (t, cy) k = some u →
        PcIn ag (Asm.seqSize A (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g))) u.1
  /-- Under the hypotheses of `Laws.run_tail`, the states of the tail before its end lie within
  its code. -/
  tail_in : ∀ {oracle lo N j g cy} {ra : UInt64} {fn : Lin.Fn} {code : List UInt8}
      {t : MState A.isa.Regs} {a : UInt64}, P.funs[g]? = some fn → D.fnOk fn = true →
    A.isa.sp t.regs = wa lo j → C.ok a lo j → j + C.next fn ≤ N →
    (if C.lra fn then C.ra t.regs else word t.mem lo (j + C.raW fn)) = ra →
    Asm.encodeAll A.isa (AO.tail (AO.record P g) (C.fw fn) (C.saveB fn) (saveList C P g)) =
      some code →
    t.mem.CodeAt (A.isa.pc t.regs) code → t.mem.WxorX → Region t.mem lo N →
    t.world.halted = false → O.Ok t → (∀ t' : MState A.isa.Regs, A.isa.pc t'.regs = ra → O.Ok t') →
    RunBefore abi oracle (PcIn (A.isa.pc t.regs) code.length) (t, cy)
      (AO.tail (AO.record P g) (C.fw fn) (C.saveB fn) (saveList C P g)).length

section Run
variable {AO : AbiOps A O} {abi : Abi A.isa} {C : Conv A} {D : Selector A} {P : Lin.Prog}
  {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat} {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat}
  {AP : Asm.Prog A} {symTab : String → Option UInt64} {lo N : Nat}

/-- The argument moves of a call put argument word `i` into argument register `b + i`, when the
callee reads location `k + b + i` at its entry, by one parallel move and change no other register
but `tmpA`. -/
theorem Laws.run_argLd (hL : AO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {b : Nat}
    {args : List Operand} (hbelow : Lin.OpsBelow args fn.frame) (hn : b + args.length ≤ AO.nArg)
    {ent : Nat → Bool} {al : List A.isa.Instr} (hal : AO.argLd C.k C.c b ent args = some al) :
    ∃ t', runIs abi oracle al m = some t' ∧ (∀ i ∈ al, StraightC C abi oracle i) ∧ t'.mem = m.mem ∧
      t'.world = m.world ∧ A.isa.sp t'.regs = A.isa.sp m.regs ∧ O.Ok t' ∧
      (∀ r, (∀ q, q < args.length → r ≠ AO.argR (b + q)) → r ≠ AO.tmpA →
        O.get t'.regs r = O.get m.regs r) ∧
      ∀ q, q < args.length → ent (C.k + (b + q)) = true →
        O.get t'.regs (AO.argR (b + q)) = (args.map (Operand.eval s.frame)).getD q 0 := by
  have hc := hL.nArg_le
  have hloc : ∀ i, i < args.length → AO.argR (b + i) = O.preg (C.k + (b + i)) := fun i hi =>
    (hL.argR_loc _ (by omega)).symm
  obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8⟩ := run_ldMovesSub hO hE hM hok hbelow
    (fun i hi => by rw [hloc i hi]; exact hO.ld_preg _ (by omega))
    (fun i i' hi hi' he => by
      rw [hloc i hi, hloc i' hi'] at he
      have := hO.preg_inj _ _ (by omega) (by omega) he; omega)
    (fun i hi => by rw [hloc i hi]; exact hL.tmpA_ne _ (by omega)) hL.tmpA_ld
    (keepMoves_sublist _ _ _ b args) hal
  exact ⟨t', h1, h2, h3, h4, h5, h6, h7, fun q hq he => h8 q hq (mem_keepMoves b args q hq he)⟩

/-- Every call of `P` passes each location live at the callee's entry, so the callee reads no
location that the call leaves unset. -/
def ArgsCover (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog) : Prop :=
  ∀ (i : Nat) (fn : Lin.Fn) (pc g : Nat) (args : List Operand) (d : Nat),
    P.funs[i]? = some fn → fn.code[pc]? = some (.call g args d) →
    ∀ x, RegAlloc.Live.liveIn lvo g 0 x = true → x < args.length

/-- The argument check establishes `ArgsCover`. -/
theorem argsCover_of {lvo : Option RegAlloc.LiveSets} {P : Lin.Prog}
    (h : RegAlloc.Live.argsOk lvo P = true) : ArgsCover lvo P :=
  fun _ _ _ _ _ _ hfn hi _ hx => RegAlloc.Live.argsOk_spec h hfn hi hx

theorem savedFrame_keep {lo : Nat} {sv : Nat → Bool} {mem : Memory} {j' : Nat}
    {fr : Flat.Frame} : savedFrame lo sv (fun _ => true) mem j' fr = fr :=
  funext fun x => by simp [savedFrame]

/-- Argument moves that change only the argument registers from `b` on and `tmpA` keep every
location register below `k`, because those are not argument registers. -/
theorem Laws.argLd_keeps (hL : AO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    {regs regs' : A.isa.Regs} {b n : Nat} (hn : b + n ≤ AO.nArg)
    (hother : ∀ r, (∀ q, q < n → r ≠ AO.argR (b + q)) → r ≠ AO.tmpA →
      O.get regs' r = O.get regs r) :
    ∀ y, y < C.k → C.reg regs' y = C.reg regs y := by
  have hc := hL.nArg_le
  intro y hy
  rw [hO.reg_get _ _ (by omega), hO.reg_get _ _ (by omega)]
  refine hother _ (fun q hq he => ?_) (hL.tmpA_ne _ (by omega))
  rw [← hL.argR_loc _ (by omega)] at he
  have := hO.preg_inj _ _ (by omega) (by omega) he; omega

/-- The case `call g args d` under the standard convention: the call block and the callee's
entry run from a related state to the callee's first label, related to the Lin state after the
call. The callee's entry live set lies in the argument locations (`RegAlloc.Live.entryIn`), each
call passes those locations (`ArgsCover`) and the callee keeps every preserved location it
writes in its save words, so the caller keeps every location. -/
theorem Laws.sim_call (hL : AO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    (hsel : select D P = .ok AP) (hwf : P.Wf) (hB : C.need P ≤ 8 * N)
    (hent : RegAlloc.Live.entryIn C.k AO.nArg (C.live.live P) = true)
    (hcov : ArgsCover (C.live.live P) P) {own : Bool}
    (hown : own = true → AO.OwnLaws abi C D P := by intro h; cases h) :
    StepOkFill abi C P AP symTab lo N (C.flex P) cnt
      (fun i => ∃ g args d, i = .call g args d ∧ HasCode P g) own := by
  intro oracle costModel s s' m cy fn f a j ins _ hM hi ⟨g, args, d, he, hcg⟩ hfill hs
  subst he
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨hg, hargs, gf, hgf, hal, -⟩ := hC.wf
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_call, hgf] at hsi
  simp only [callBlock] at hsi
  split at hsi
  rotate_left
  · cases hsi
  rename_i hlen
  split at hsi
  rotate_left
  · cases hsi
  rename_i al rw hal' hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  obtain ⟨_, _, _, hk', -⟩ := select_spec hsel
  obtain ⟨fg, hfg, hsfg⟩ := hk' g gf hgf
  have hok := hC.sel.ok
  have hnr : ¬ AO.maxRet < gf.ret.length := Nat.not_lt.2 (hL.fnOk_ret gf hsfg.ok)
  have hjN := (matchAt_room hM).1
  -- the static bound leaves room for the callee's frame and block below word `j`
  have hnext : C.next gf ≤ j := by
    have := hM.room_call hB hi hg hgf; have := C.next_le gf; omega
  obtain ⟨j', hj⟩ : ∃ j', j' + C.next gf = j := ⟨j - C.next gf, by omega⟩
  -- the argument moves
  obtain ⟨t, hrun, hst, hmem, hw, hsp, hOk, hother, hargv⟩ := hL.run_argLd (oracle := oracle) hO hE hM hok
    (fun x hx => hargs x (List.mem_of_mem_drop hx)) (by simp; omega) hal'
  have hcode := hC.code
  simp only [callOps, ite_eq_right hnr, List.append_nil, List.append_assoc] at hcode
  obtain ⟨hc₁, hc₂⟩ := seqAt_append hl hcode
  obtain ⟨hc₂, -⟩ := seqAt_append hl hc₂
  -- the callee's symbol is assigned, because the call to it resolves
  obtain ⟨ag, hag⟩ := hL.xfer_sym hc₂
  rw [show f.refAddr symTab a (.sym (fnSym g)) = symTab (fnSym g) from rfl, ← hsfg.name] at hag
  obtain ⟨ag, hag, hentry, _⟩ := fn_code hl hM.loaded (List.mem_of_getElem? hfg) hag
  rw [hsfg.entry, hL.sel_entry g gf hgf (hcg gf hgf)] at hentry
  obtain ⟨hrunA, -, hpcA, hallA⟩ := Ops.run_ops (oracle := oracle) hO hl hil cy hc₁ hM.rip hM.wx hst hrun
  -- the transfer and the callee's entry
  have hfa := hM.syms fg (List.mem_of_getElem? hfg) ag hag
  have hokg : C.ok ag lo j' := by
    rw [show j' = j - C.next gf by omega]; exact hL.ok_call hM.ok hfa hnext
  obtain ⟨t', L₂, hcallAt, hafter, hpc₂, hsp₂, hra₂, hsv₂, hw₂, hF₂, hlow₂, hR₂, hq₂, hdk₂, hk₂, hB₂⟩ :=
    hL.run_call (oracle := oracle) (cy := cy + al.length) (symTab := symTab) (hmem ▸ hc₂)
      (by rw [← hsfg.name]; exact hag) (hmem ▸ hentry) (fun _ => rfl) hpcA hfa hokg
      (by rw [hsp, hM.sp, hj]) hgf hsfg.ok (by omega) (hmem ▸ hM.region)
      (hmem ▸ hM.wx) (by rw [hw, hM.world]; exact hM.run) hOk (runIs_regOk hst hrun hM.regOk)
  have L := Leg.trans (Leg.of_run hrunA (hallA.mono fun x hx => ⟨j, by omega, hjN, hx.trans hM.sp⟩) :
    Leg abi oracle (SpFrom lo N j') m cy al.length t) L₂
  have hc := hL.nArg_le
  have hreg₀ := hL.argLd_keeps hO (by simp; omega) hother
  have hreg : ∀ y, y < C.k → C.reg t'.regs y = C.reg m.regs y := fun y hy => by
    rw [hO.reg_get _ _ (by omega), hk₂ y (by omega), ← hO.reg_get _ _ (by omega), hreg₀ y hy]
  -- the call-site state `t` is the counted entry, where the oracle gives the callee's gap
  have hcnt := hL.cnt_call s.fn s.pc fn g args d gf al hgf hal'
  have hrun₀ : t.world.halted = false := by rw [hw, hM.world]; exact hM.run
  -- the transfer lies within the call's block, so `t` is at a call site of the program
  have hsite : ownSite P AP symTab (A.isa.pc t.regs) = true := by
    rw [hpcA]; refine ownSite_of_block hM.hfn hM.hf hM.addr hC.blk ?_
    simp only [callOps, ite_eq_right hnr, List.append_nil, Asm.seqSize_append, hL.xfer_len]
    have := hL.xfer_pos; omega
  -- the argument moves run the call's block, the transfer is at `hsite` and the entry is the
  -- callee's code
  have hownB : own = true → OwnBefore abi P AP symTab oracle m cy
      (al.length + (1 + (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)).length)) := by
    intro ho
    have hle : Asm.seqSize A (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)) ≤
        Asm.seqSize A fg.code := by
      rw [← hL.sel_entry g gf hgf (hcg gf hgf), ← hsfg.entry, Asm.Fn.code, Asm.seqSize_append]; omega
    have hin : RunBefore abi oracle (fun x => ownSite P AP symTab (A.isa.pc x.regs) = true)
        (t, cy + al.length) (1 + (AO.entry (AO.record P g) (C.fw gf) (C.saveB gf) (saveList C P g)).length) := by
      intro k hk u hu
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · cases hu; exact hsite
      obtain ⟨off, hoff, hx⟩ := (hown ho).call_in (oracle := oracle) (cy := cy + al.length)
        (symTab := symTab) (hmem ▸ hc₂) (by rw [← hsfg.name]; exact hag) (hmem ▸ hentry) (fun _ => rfl)
        hpcA hfa hokg (by rw [hsp, hM.sp, hj]) hgf hsfg.ok (by omega) (hmem ▸ hM.region)
        (hmem ▸ hM.wx) (by rw [hw, hM.world]; exact hM.run) hOk (runIs_regOk hst hrun hM.regOk) k hk0 hk u hu
      rw [hx]; exact ownSite_of_code hgf hfg hag (by omega)
    refine (ownBefore_of_block hM hC.blk ((Ops.run_ops_pcIn hO hl hil cy hc₁ hM.rip hM.wx hst hrun).mono
      fun _ h => h.mono ?_)).add hrunA hin
    simp only [AbiOps.callOps, ite_eq_right hnr, List.append_nil, Asm.seqSize_append]; omega
  obtain ⟨hgap, hdrop, hbytes⟩ :=
    hfill g gf fg ag al.length t hgf (hcg gf hgf) hfg hag hrunA (quiet_of_keep hil hrunA hallA)
      hrun₀ hsite hcallAt
  -- the fill's bytes are the machine's at the callee's block, which the entry does not write
  have hoff := C.off_data gf
  have hnx := C.next_ge gf
  have hbase : A.isa.sp t.regs - UInt64.ofNat (8 * (C.next gf - C.off gf)) = wa lo (j' + C.off gf) := by
    rw [hsp, hM.sp, wa_sub_words (by omega) (by have := hM.region.top; omega)]; congr 1; omega
  have hblk : ∀ o, o < gf.data → (s.blocks.oracle s.blocks.calls).bytes o =
      t'.mem.bytes (wa lo (j' + C.off gf) + UInt64.ofNat o) := fun o ho => by
    rw [hbytes o ho, hbase]
    exact (bytes_of_words gf.data_le_dataW (fun i h1 h2 => hdk₂ i h1 h2) o ho).symm
  simp only [Lin.exec, Option.getD_some, hgf, Option.map_some]
  let cf : Flat.Frame := fun x =>
    if x < C.k + C.c then C.reg t'.regs x else word t'.mem lo (j' + x - C.slotB)
  have hM' : MatchAt C P AP symTab lo N ⟨g, 0, cf,
      ⟨s.fn, s.pc + 1, savedFrame lo (C.saves P g) (fun _ => true) t'.mem (j' + C.saveB gf) s.frame,
        d⟩ :: s.stack, s.blocks.enterHeap s.mem gf.data, s.world, s.clock, s.blocks.push gf.data⟩
      t' gf fg ag j' :=
    matchAt_call hM hi hg hgf hfg hag hj
      ⟨by rw [hw₂, hw], hmem ▸ hF₂, hmem ▸ hlow₂, hR₂, hokg,
        by rw [hpc₂]; simp only [Asm.Fn.labelOff, hsfg.entry, hL.sel_entry g gf hgf (hcg gf hgf),
            Asm.blocksOff, Nat.add_zero],
        hsp₂, hB₂⟩ (fun x _ => rfl)
      (by rw [hra₂, hL.retOff s.fn s.pc g args d gf al hgf hal', callOps, ite_eq_right hnr,
            List.append_nil, Asm.seqSize_append]
          simp only [UInt64.ofNat_add, UInt64.add_assoc])
      (fun q hq hq' => by rw [hq₂ q hq' (Or.inr (by omega)), hmem])
      (fun _ _ _ => rfl)
      (fun x hx _ => by
        have hx' := C.saves_lt _ _ _ hx
        rw [hsv₂ x hx, ← hO.reg_get _ _ (by omega), hreg₀ x (by omega)])
      (fun x hx _ => hreg x hx) ⟨hgap, hdrop, hblk⟩
  -- the transfer is the leg's one counted entry
  have hentryT : ownEntry P AP symTab t = true := by
    simp only [ownEntry, hcallAt, hsite, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
      show t.world.halted = false by rw [hw, hM.world]; exact hM.run, true_and]
    exact ⟨fg, List.mem_iff_getElem?.2 ⟨g, by
      rw [List.getElem?_take, ite_eq_left (List.getElem?_eq_some_iff.1 hgf).1]; exact hfg⟩, hag⟩
  refine ⟨_, t', L.run, Or.inl ⟨_, ?_, gf, fg, ag, j', hM'⟩, fun h => absurd h (by omega),
    L.all.mono fun x ⟨i, h1, h2, h3⟩ => spBound_of_match hM' h1 h2 h3, ?_,
    .mk (LegEntries.of_call (by omega) hi hrunA (quiet_of_keep hil hrunA hallA) hentryT hafter) hownB⟩
  · rw [savedFrame_keep]
    refine RegAlloc.Live.R_callLive P (fun x hx => ?_) fun _ _ => rfl
    obtain ⟨hx1, hx2⟩ := RegAlloc.Live.liveIn_entry hent hx
    have hxa := hcov _ _ _ _ _ _ hM.hfn hi x hx
    have hq : x - C.k < (args.drop C.k).length := by simp; omega
    show (if x < C.k + C.c then _ else _) = _
    rw [ite_eq_left (by omega), hO.reg_get _ _ (by omega), hk₂ x (by omega),
      show x = C.k + (0 + (x - C.k)) by omega, hL.argR_loc _ (by omega),
      hargv _ hq (by rwa [← show x = C.k + (0 + (x - C.k)) by omega])]
    simp [Flat.Frame.ofList, List.getD_eq_getElem?_getD]
  · simp only [callOps, ite_eq_right hnr, List.append_nil] at hcnt ⊢
    omega

/-- The return block of `fn` moves the returned words into the result registers and runs the
tail. Run from a related state, it reaches the return address in word `j + raW F`, when a
state at that address satisfies `Ok`, with the stack pointer at the caller's frame word
`j + next F`. The returned words are in the result registers, the location registers below `k`
hold what the caller sees, and memory, the world and the convention's register invariant are
kept. -/
theorem Laws.run_retBlock (hL : AO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true)
    (hbelow : Lin.OpsBelow fn.ret fn.frame) {rl : List A.isa.Instr}
    (hrl : AO.retLd C.k C.c fn.ret = some rl) (hjN : j + C.next fn ≤ N)
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
      ((rl ++ AO.tail (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn)).map O.op))
    (hraOk : ∀ t : MState A.isa.Regs,
      A.isa.pc t.regs = (if C.lra fn then C.ra m.regs else word m.mem lo (j + C.raW fn)) → O.Ok t)
    (cy : Nat) :
    ∃ t, LegE abi oracle (SpFrom lo N j) NoCall m cy (rl.length +
        (AO.tail (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn)).length) t ∧
      (AO.OwnLaws abi C D P → RunBefore abi oracle (PcIn (a + UInt64.ofNat (f.labelOff s.pc))
        (Asm.seqSize A ((rl ++ AO.tail (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn)).map O.op)))
        (m, cy) (rl.length + (AO.tail (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn)).length)) ∧
      A.isa.pc t.regs = (if C.lra fn then C.ra m.regs else word m.mem lo (j + C.raW fn)) ∧
      A.isa.sp t.regs = wa lo (j + C.next fn) ∧ t.mem = m.mem ∧ t.world = m.world ∧
      (∀ i, i < fn.ret.length →
        O.get t.regs (AO.resR i) = (fn.ret.map (Operand.eval s.frame)).getD i 0) ∧
      (∀ x, x < C.k →
        O.get t.regs (O.preg x) = callerView lo (C.saves P s.fn) m.mem (j + C.saveB fn) (C.reg m.regs) x) ∧
      C.tailOut lo m.mem j fn t.regs ∧ C.regOk symTab t.regs := by
  have hret := hL.fnOk_ret fn hok
  have R := hL.res
  have hret' : fn.ret.length ≤ AO.res.maxRet := hL.fnOk_ret fn hok
  obtain ⟨t1, h1, hs1, hm1, hw1, hsp1, ok1, hk1, hv1⟩ := run_ldMoves (b := 0) hO hE hM hok hbelow
    (fun i hi => R.resR_ld _ (by omega))
    (fun i i' hi hi' he => R.resR_inj i i' (by omega) (by omega) (by simpa using he))
    (fun i hi => R.resR_tmp _ (by omega)) R.tmpR_ld hrl
  rw [List.map_append] at hcode
  obtain ⟨hc₁, hc₂⟩ := seqAt_append hl hcode
  obtain ⟨hrunA, -, hpcA, hallA⟩ := Ops.run_ops (oracle := oracle) hO hl hil cy hc₁ hM.rip hM.wx hs1 h1
  obtain ⟨ins, code, hr, he, hcd⟩ := hc₂
  rw [hO.resolveAt_op] at hr
  cases hr
  obtain ⟨t, L₃, hpc₃, hsp₃, hm₃, hw₃, hres₃, hpreg₃, hT₃, hB₃⟩ := hL.run_tail (oracle := oracle)
    (cy := cy + rl.length) (ra := if C.lra fn then C.ra m.regs else word m.mem lo (j + C.raW fn)) hM.hfn hok
    (hsp1.trans hM.sp) hM.ok hjN (by rw [hm1, runIs_ra hs1 h1]) he (by rw [hpcA, hm1]; exact hcd) (hm1 ▸ hM.wx)
    (hm1 ▸ hM.region) (by rw [hw1]; exact hM.halted) ok1 hraOk
  -- the moves lie in the block's first part and the tail in the rest
  have hin : AO.OwnLaws abi C D P → RunBefore abi oracle (PcIn (a + UInt64.ofNat (f.labelOff s.pc))
      (Asm.seqSize A ((rl ++ AO.tail (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn)).map O.op)))
      (m, cy) (rl.length + (AO.tail (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn)).length) := by
    intro hW
    have h₂ := hW.tail_in (oracle := oracle) (cy := cy + rl.length)
      (ra := if C.lra fn then C.ra m.regs else word m.mem lo (j + C.raW fn)) hM.hfn hok
      (hsp1.trans hM.sp) hM.ok hjN (by rw [hm1, runIs_ra hs1 h1]) he (by rw [hpcA, hm1]; exact hcd)
      (hm1 ▸ hM.wx) (hm1 ▸ hM.region) (by rw [hw1]; exact hM.halted) ok1 hraOk
    rw [hpcA, (Asm.resolveAt_size hl _ _ _ _ (hO.resolveAt_op (refAddr := f.refAddr symTab a) _ 0) he).1]
      at h₂
    rw [List.map_append, Asm.seqSize_append]
    exact (Ops.run_ops_pcIn hO hl hil cy hc₁ hM.rip hM.wx hs1 h1).mono (fun _ h => h.mono (by omega))
      |>.add hrunA (h₂.mono fun _ h => h.shift)
  refine ⟨t, LegE.trans ⟨hrunA, hallA.mono fun x hx => ⟨j, Nat.le_refl _, by omega,
    hx.trans hM.sp⟩, RunBefore.of_keep hil hrunA hallA⟩ L₃, hin, hpc₃, hsp₃, hm₃.trans hm1, by rw [hw₃, hw1], fun i hi => ?_,
    fun x hx => ?_, hm1 ▸ hT₃, hB₃ symTab (runIs_regOk hs1 h1 hM.regOk)⟩
  · rw [hres₃ i (by omega)]; simpa [AbiOps.res] using hv1 i hi
  · rw [hpreg₃ x hx]
    simp only [callerView]
    split
    · rw [hm1]
    · rw [hk1 _ (fun q hq e => R.resR_ne q x (by omega) hx (by simpa using e.symm))
        (R.tmpR_ne x (by omega)), hO.reg_get _ _ (by omega)]

/-- A location below `k` that a call's results are written to is one that the caller saves, so
the caller sees the result after the return and not the value it saved. -/
theorem Laws.saves_result (hL : AO.Laws abi C D P cnt) {g ga pc d : Nat} {fn fa : Lin.Fn}
    {args : List Operand} (hfn : P.funs[g]? = some fn) (hfa : P.funs[ga]? = some fa)
    (hcall : fa.code[pc]? = some (.call g args d)) (hdst : d + fn.ret.length ≤ fa.frame) :
    ∀ x, x < C.k → d ≤ x → x < d + fn.ret.length → C.saves P ga x = true := by
  intro x hxk h1 h2
  rw [hL.saves]
  cases h : abiSaves C.k P ga x
  · have := abiSaves_spec hfa hxk (by omega) h (List.mem_of_getElem? hcall)
      (by simp [RegAlloc.Live.defs, RegAlloc.retLen, hfn]; omega)
    cases this
  · rfl

/-- The case `ret` under the standard convention. The callee's return block runs, and then, back
in the caller's call block, the moves of the returned words into their locations. A preserved
location among the call's results is one the caller saves, so the results do not overwrite a
register the caller's own caller needs. -/
theorem Laws.sim_ret (hL : AO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P) {own : Bool}
    (hown : own = true → AO.OwnLaws abi C D P := by intro h; cases h) :
    StepOkAt abi C P AP symTab lo N (C.flex P) cnt (fun i => i = .ret) own := by
  intro oracle costModel s s' m cy fn f a j ins _ hM hi he hs
  subst he
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  cases hst : s.stack with
  | nil => simp [Lin.step, Lin.exec, hM.run, hM.hfn, hi, hst, Lin.Instr.memOk] at hs
  | cons act st =>
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_ret _ _ _ hM.hfn] at hsi
  simp only [retBlock] at hsi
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
  have R := hL.res
  have hret' : fn.ret.length ≤ AO.res.maxRet := hL.fnOk_ret fn hok
  -- the caller's call block
  obtain ⟨bc, dc, hbc, hsic, hcodec, hsfc⟩ := block_at hl hsel hM.loaded hfa hfc haddr hcall
  obtain ⟨_, -, gf, hgf, hal, hdst⟩ := (hwf.2 act.fn fa hfa).2 _ (List.mem_of_getElem? hcall)
  rw [hM.hfn] at hgf
  cases hgf
  rw [hL.sel_call, hM.hfn] at hsic
  simp only [callBlock] at hsic
  split at hsic
  rotate_left
  · cases hsic
  split at hsic
  rotate_left
  · cases hsic
  rename_i al rw hal' hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsic
  obtain ⟨rfl, rfl⟩ := hsic
  rw [hL.retOff _ _ _ _ _ fn al hM.hfn hal'] at hra
  -- the callee's return block
  obtain ⟨m₃, L₃, hin₃, hpc₃, hsp₃, hmem₃, hw₃, hres₃, hcv₃, -, hB₃⟩ :=
    hL.run_retBlock hO hE hl hil hM hok hC.fwf.1 hrl (by omega) hC.code
      (fun _ h => hL.ok_pc haddrOk (by rw [h, hra])) cy
  -- the caller's result moves
  obtain ⟨-, hc₂⟩ := seqAt_append hl hcodec
  have hOk₃ : O.Ok m₃ := hL.ok_pc haddrOk (by rw [hpc₃, hra])
  obtain ⟨m₄, hr₄, hs₄, hlen₄, hS₄, hsp₄, hslot₄, hq₄, hp₄⟩ := R.run_retW (oracle := oracle) hO hE
    (List.mem_of_getElem? hfa) hsfc.ok (by have := C.fw_call fa _ _ _ (List.mem_of_getElem? hcall); omega) hdst hret hrw (hmem₃ ▸ hM.region) hsp₃
    (hL.ok_ret hM.ok haddrOk) (by rw [hw₃]; exact hM.halted) hOk₃
  dsimp only [AbiOps.res] at hp₄ hslot₄ hlen₄
  obtain ⟨hrunS, -, hpcS, hallS⟩ := Ops.run_ops (oracle := oracle) hO hl hil
    (cy + (rl.length +
      (AO.tail (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn)).length))
    (by rw [hmem₃]; exact hc₂) (by rw [hpc₃, hra, UInt64.ofNat_add, UInt64.add_assoc])
    (hmem₃ ▸ hM.wx) hs₄ hr₄
  have L := L₃.trans ⟨hrunS, hallS.mono fun x hx =>
    ⟨j + C.next fn, by omega, by omega, hx.trans hsp₃⟩, RunBefore.of_keep hil hrunS hallS⟩
  -- the callee's return block runs own code, and so do the result moves of the caller's call block
  have hownB : own = true → OwnBefore abi P AP symTab oracle m cy ((rl.length +
      (AO.tail (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn)).length) + rw.length) := fun ho =>
    (ownBefore_of_block hM hC.blk (hin₃ (hown ho))).add L₃.run
      ((Ops.run_ops_pcIn hO hl hil _ (by rw [hmem₃]; exact hc₂)
        (by rw [hpc₃, hra, UInt64.ofNat_add, UInt64.add_assoc]) (hmem₃ ▸ hM.wx) hs₄ hr₄).mono
        fun x hx => by
          obtain ⟨off, hoff, hx⟩ := hx
          rw [hx, UInt64.add_assoc, ← UInt64.ofNat_add]
          refine ownSite_of_block hfa hfc haddr hbc ?_
          simp only [Asm.seqSize_append] at hoff ⊢; omega)
  have hsv := hL.saves_result hM.hfn hfa hcall hdst
  have hLT := ResOps.ret_locs (RO := AO.res) (args := args) hO hM.hfn hroomc
    (hL.kill_call _ _ _) hCL hres₃ (fun x hx => (hcv₃ x hx).trans (hrv x hx).symm) hmem₃
    ⟨hslot₄, hq₄, hp₄⟩
  simp only [Lin.exec, hst, Option.getD_some]
  obtain ⟨s'', hR'', hM''⟩ := matchAt_ret_kill
    (fr := act.frame.writes act.dst (fn.ret.map (Operand.eval s.frame))) hM hst hfa hfc haddr
    (by have := pc_lt hcall; omega) rfl
    ⟨by rw [hS₄.world, hw₃], hmem₃ ▸ hS₄.frame, hmem₃ ▸ hS₄.low, hS₄.region,
      hL.ok_ret hM.ok haddrOk,
      (by
      have e : fc.labelOff act.pc = fc.labelOff (act.pc - 1) + Asm.seqSize A
          ((AO.callOps C.c act.dst fn.ret.length al).map O.op ++ [AO.xfer s.fn] ++
            rw.map O.op) := by
        rw [← labelOff_succ fc hbc]; congr 1; omega
      rw [hpcS, e]
      simp only [Asm.seqSize_append, UInt64.ofNat_add, UInt64.add_assoc]),
      hsp₄.trans hsp₃, runIs_regOk hs₄ hr₄ hB₃⟩ hclob hpc0 hcall
    (fun y hy hk => hLT y hy hk)
    (fun x hx hxw => by
      have := Nat.min_le_left C.k fa.frame
      have := C.off_data fa
      rw [hq₄ _ (by omega) fun x' h1 _ h3 e => by
        have := C.save_ne_slot fa x x' hx h1 (by omega); omega, hmem₃])
    (fun i hi hiN => by
      rw [hq₄ _ hiN fun x h1 _ h3 e => by
        have := C.slot_word fa x (show x < fa.frame by omega) h1; have := C.off_data fa; omega,
        hmem₃])
    (bytes_of_words fa.data_le_dataW fun i h1 h2 => by
      have := C.off_data fa
      rw [hq₄ _ (by omega) fun x h1' _ h3 e => by
        have := C.slot_word fa x (show x < fa.frame by omega) h1'; omega,
        hmem₃])
    (fun x hxk hs => by
      have hd : ¬ (act.dst ≤ x ∧ x < act.dst + fn.ret.length) := fun hd => by
        rw [hsv x hxk hd.1 hd.2] at hs; cases hs
      rw [hO.reg_get _ _ (by omega), hp₄ x (by omega), ite_eq_right hd, hcv₃ x hxk])
  refine ⟨_, m₄, L.run, Or.inl ⟨s'', hR'', fa, fc, addr, _, hM''⟩, fun h => absurd h (by
      have := List.length_pos_iff.2 (hL.tail_ne (AO.record P s.fn) (C.fw fn) (C.saveB fn)
        (saveList C P s.fn)); omega),
    L.all.mono fun x ⟨i, h1, h2, h3⟩ => spBound_of_match hM h1 h2 h3, ?_,
    .mk (quiet_of_noCall L.quiet) hownB⟩
  have := hL.cnt_ret s.fn s.pc fn rl act.dst hM.hfn hrl
  simp only [List.length_append] at this ⊢
  omega

/-- The return of the bottom activation to a caller outside the program. At a related state about
to run `ret` with no activation suspended, when an outside caller entered function `g` with
return address `ra` and preserved registers `regs`, the return block reaches `ra` with the stack
pointer at the top `N` of the stack region, the returned words in the result registers, every
register location below `k` holding the outside caller's value, what `tailOut` and `botKeep` say
of the registers and the words above the frame, and memory and the world as they were. -/
theorem Laws.run_botRet (hL : AO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    (hsel : select D P = .ok AP) (hwf : P.Wf) {g : Nat} {ra : UInt64} {regs : Nat → UInt64}
    (hbot : C.bot = .ext g ra regs) {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hst : s.stack = []) (hi : fn.code[s.pc]? = some .ret)
    (hraOk : ∀ t : MState A.isa.Regs, A.isa.pc t.regs = ra → O.Ok t) (cy : Nat) :
    ∃ n t, LegE abi oracle (SpFrom lo N j) NoCall m cy n t ∧ 0 < n ∧ n ≤ cnt s.fn s.pc fn .ret ∧
      A.isa.pc t.regs = ra ∧ A.isa.sp t.regs = wa lo N ∧ t.mem = m.mem ∧ t.world = m.world ∧
      (∀ i, i < fn.ret.length →
        O.get t.regs (AO.resR i) = (fn.ret.map (Operand.eval s.frame)).getD i 0) ∧
      (∀ x, x < C.k → O.get t.regs (O.preg x) = regs x) ∧ C.tailOut lo m.mem j fn t.regs ∧
      C.botKeep lo m.mem j fn regs ∧ C.regOk symTab t.regs := by
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_ret _ _ _ hM.hfn] at hsi
  simp only [retBlock] at hsi
  split at hsi
  · cases hsi
  rename_i rl hrl
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hF := hM.frames
  rw [hst] at hF
  have hB := hF.2.2.1
  unfold BotOk at hB
  rw [hbot] at hB
  obtain ⟨hjN, hlra, hret, hregs, hkeep⟩ := hB
  rw [calleeFn_eq hM.hfn] at hjN hlra hkeep hregs
  simp only [retVal, calleeFn_eq hM.hfn, hlra, Bool.false_eq_true, ite_false] at hret
  obtain ⟨t, L, -, hpc, hsp, hmem, hw, hres, hcv, hT, hB'⟩ :=
    hL.run_retBlock hO hE hl hil hM hC.sel.ok hC.fwf.1 hrl (by omega) hC.code
      (fun t h => hraOk t (by rw [h, hlra]; simpa using hret)) cy
  refine ⟨_, t, L, ?_, ?_, by rw [hpc, hlra]; simpa using hret, by rw [hsp, hjN], hmem, hw,
    hres, fun x hx => by rw [hcv x hx, ← hregs x hx], hT, hkeep, hB'⟩
  · have := List.length_pos_iff.2 (hL.tail_ne (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn))
    omega
  · have := hL.cnt_ret s.fn s.pc fn rl 0 hM.hfn hrl
    simp only [List.length_append] at this ⊢
    omega

end Run

end AbiOps

end Millipede.Sel
