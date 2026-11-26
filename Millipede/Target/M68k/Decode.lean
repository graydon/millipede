module

public import Millipede.Target.M68k.Encode

@[expose] public section

/-!
# The 68020 decoder and the codec laws

`decode bs` reads the bytes as big-endian words and decodes in two stages. First `parse`
dispatches on the operation word, reads its fields and the operands' extension words, and
ignores bits that do not select the class. Then `decode` re-encodes the parsed instruction and
accepts it only if it is valid and its words are exactly the words read, so the decoder accepts
precisely the encodings of valid instructions.

The laws say that decoding inverts encoding for every valid instruction, and that a decoded
instruction never claims more bytes than it was given.
-/

namespace Millipede.M68k

/-- The big-endian words of a list of bytes, which drops an odd last byte. -/
def toWords : List UInt8 → List Nat
  | b0 :: b1 :: rest => (b0.toNat * 256 + b1.toNat) :: toWords rest
  | _ => []

/-- A register number read from a number. -/
abbrev rg (x : Nat) : Reg := BitVec.ofNat 3 x

/-- Decode an operand of size `sz` from its mode and register fields, reading its extension
words from `ws`, and give the words after them. -/
def decodeEa (m r : Nat) (sz : Size) (ws : List Nat) : Option (Ea × List Nat) :=
  if m = 0 then some (.dr (rg r), ws)
  else if m = 1 then some (.ar (rg r), ws)
  else if m = 2 then some (.ind (rg r), ws)
  else if m = 5 then
    match ws with
    | d :: ws => some (.disp (rg r) (BitVec.ofNat 16 d), ws)
    | [] => none
  else if m = 6 then
    match ws with
    | x :: ws => some (.idx (rg r) ⟨decide (x / 32768 % 2 = 1), rg (x / 4096),
        decide (x / 2048 % 2 = 1), BitVec.ofNat 2 (x / 512)⟩ (BitVec.ofNat 8 x), ws)
    | [] => none
  else if m = 7 ∧ r = 1 then
    match ws with
    | h :: l :: ws => some (.abs (BitVec.ofNat 32 (h * 65536 + l)), ws)
    | _ => none
  else if m = 7 ∧ r = 4 then
    if sz = .l then
      match ws with
      | h :: l :: ws => some (.imm (BitVec.ofNat 32 (h * 65536 + l)), ws)
      | _ => none
    else
      match ws with
      | v :: ws => some (.imm (BitVec.ofNat 32 v), ws)
      | [] => none
  else none

/-- Decode a displacement from the byte `b` of the operation word and the words after it. -/
def decodeDisp (b : Nat) (ws : List Nat) : Option Disp :=
  if b = 0 then
    match ws with
    | d :: _ => some (.w (BitVec.ofNat 16 d))
    | [] => none
  else if b = 255 then
    match ws with
    | h :: l :: _ => some (.l (BitVec.ofNat 32 (h * 65536 + l)))
    | _ => none
  else some (.b (BitVec.ofNat 8 b))

/-- The lenient parser of the words of an instruction. -/
def parse : List Nat → Option Instr
  | [] => none
  | w :: ws =>
    let hi := w / 4096
    let rn := rg (w / 512)
    let ea (sz : Size) (ws : List Nat) := decodeEa (w / 8 % 8) (w % 8) sz ws
    if hi = 0 then
      match ws with
      | h :: l :: _ =>
        some (.aluImm (AluOp.ofImmBits (w / 512 % 8)) (BitVec.ofNat 32 (h * 65536 + l)) (rg w))
      | _ => none
    else if hi < 4 then
      let sz := Size.ofMoveBits hi
      (ea sz ws).bind fun (s, ws) =>
        if w / 64 % 8 = 1 then some (.movea sz s rn)
        else (decodeEa (w / 64 % 8) (w / 512 % 8) sz ws).map fun (d, _) => .move sz s d
    else if hi = 4 then
      let top := w / 64
      if top = 0x112 then some (.neg (rg w))
      else if top = 0x11A then some (.not (rg w))
      else if top = 0x121 then some (.swap (rg w))
      else if top = 0x122 then some (.ext .bw (rg w))
      else if top = 0x123 then some (.ext .wl (rg w))
      else if top = 0x127 ∧ w / 8 % 8 = 0 then some (.ext .bl (rg w))
      else if top = 0x128 ∨ top = 0x129 ∨ top = 0x12A then
        (ea (Size.ofBits (top - 0x128)) ws).map fun (s, _) => .tst (Size.ofBits (top - 0x128)) s
      else if top = 0x130 ∨ top = 0x131 then
        match ws with
        | x :: ws => (ea .l ws).map fun (s, _) =>
          if top = 0x130 then .mul (decide (x / 2048 % 2 = 1)) s (rg (x / 4096))
          else .divu s (rg x)
        | [] => none
      else if top = 0x139 then
        if w % 64 = 0 then some .trap
        else if w % 64 / 8 = 2 then
          match ws with
          | d :: _ => some (.link (rg w) (BitVec.ofNat 16 d))
          | [] => none
        else if w % 64 / 8 = 3 then some (.unlk (rg w))
        else some .rts
      else if top = 0x13A then (ea .l ws).map fun (s, _) => .jsr s
      else if top = 0x13B then (ea .l ws).map fun (s, _) => .jmp s
      else if w / 64 % 8 = 7 then (ea .l ws).map fun (s, _) => .lea s rn
      else none
    else if hi = 5 then
      if w / 64 % 4 = 3 then some (.scc (Cond.ofBits (w / 256 % 16)) (rg w))
      else (ea .l ws).map fun (d, _) => .addq (decide (w / 256 % 2 = 1)) rn d
    else if hi = 6 then
      (decodeDisp (w % 256) ws).map fun d =>
        if w / 256 % 16 = 1 then .bsr d else .bcc (Cond.ofBits (w / 256 % 16)) d
    else if hi = 7 then some (.moveq rn (BitVec.ofNat 8 w))
    else if hi = 0xE then
      some (if w / 32 % 2 = 0 then .shImm (ShOp.ofBits (w / 8 % 4 * 2 + w / 256 % 2)) rn (rg w)
        else .shReg (ShOp.ofBits (w / 8 % 4 * 2 + w / 256 % 2)) rn (rg w))
    else if w / 64 % 8 = 6 then
      if hi = 0xB then some (.alu .eor (.dr rn) (rg w))
      else if hi = 9 then some (.addx true (rg w) rn)
      else some (.addx false (rg w) rn)
    else
      let op := if hi = 8 then AluOp.or else if hi = 9 then .sub else if hi = 0xB then .cmp
        else if hi = 0xC then .and else .add
      (ea .l ws).map fun (s, _) => .alu op s rn

/-- The decoder, which returns the instruction at the start of the bytes and its length. -/
def decode (bs : List UInt8) : Option (Instr × Nat) :=
  let ws := toWords bs
  (parse ws).bind fun i =>
    if i.valid && ws.take (words i).length == words i then some (i, 2 * (words i).length)
    else none

end Millipede.M68k

namespace Millipede.M68k

/-! ## Bounds -/

theorem Ea.mode_lt (e : Ea) : e.mode < 8 := by cases e <;> simp [Ea.mode]
theorem Ea.reg_lt (e : Ea) : e.reg < 8 := by
  cases e <;> simp only [Ea.reg] <;> first | decide | exact BitVec.isLt _

theorem Ea.mode_dr (n : Reg) : (Ea.dr n).mode = 0 := rfl
theorem Ea.mode_ar (n : Reg) : (Ea.ar n).mode = 1 := rfl
theorem Ea.reg_dr (n : Reg) : (Ea.dr n).reg = n.toNat := rfl
theorem Ea.reg_ar (n : Reg) : (Ea.ar n).reg = n.toNat := rfl

theorem Ea.ext_lt {e : Ea} {sz : Size} {w : Nat} (h : w ∈ e.ext sz) : w < 65536 := by
  revert w
  cases e <;> simp only [Ea.ext] <;> (try split) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Xn.word] <;> grind [BitVec.isLt, Bool.toNat_le]

theorem Disp.enc1_lt (d : Disp) : d.enc.1 < 256 := by cases d <;> simp [Disp.enc] <;> grind [BitVec.isLt]

theorem Disp.enc2_lt {d : Disp} {w : Nat} (h : w ∈ d.enc.2) : w < 65536 := by
  revert w
  cases d <;> simp only [Disp.enc, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] <;> grind [BitVec.isLt]

theorem Size.moveBits_le (o : Size) : 1 ≤ o.moveBits ∧ o.moveBits ≤ 3 := by cases o <;> decide
theorem Size.bits_le (o : Size) : o.bits ≤ 2 := by cases o <;> decide
theorem Cond.bits_lt (o : Cond) : o.bits < 16 := by cases o <;> decide
theorem AluOp.bits_le (o : AluOp) : 8 ≤ o.bits ∧ o.bits ≤ 13 := by cases o <;> decide
theorem AluOp.immBits_le (o : AluOp) : o.immBits ≤ 6 := by cases o <;> decide
theorem ShOp.bits_le (o : ShOp) : o.bits ≤ 7 := by cases o <;> decide
theorem ExtK.bits_le (o : ExtK) : o.bits ≤ 7 := by cases o <;> decide

theorem opword_lt (i : Instr) : opword i < 65536 := by
  cases i <;> simp only [opword, Ea.field] <;> (try split) <;>
    grind [Ea.mode_lt, Ea.reg_lt, BitVec.isLt, Bool.toNat_le, Size.moveBits_le, Size.bits_le,
      Cond.bits_lt, AluOp.bits_le, AluOp.immBits_le, ShOp.bits_le, ExtK.bits_le, Disp.enc1_lt]

theorem words_lt (i : Instr) : ∀ w ∈ words i, w < 65536 := by
  intro w hw
  simp only [words, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact opword_lt i
  · cases i <;> simp only [extWords] at hw <;> (try split at hw) <;>
      (try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw) <;>
      grind [→ Ea.ext_lt, → Disp.enc2_lt, BitVec.isLt, Bool.toNat_le]

/-! ## The codec laws -/

theorem toWords_length : ∀ bs : List UInt8, 2 * (toWords bs).length ≤ bs.length
  | b0 :: b1 :: rest => by have := toWords_length rest; simp only [toWords, List.length_cons]; omega
  | [] | [_] => by simp [toWords]

theorem toWords_append (ws : List Nat) (h : ∀ w ∈ ws, w < 65536) (rest : List UInt8) :
    toWords (ws.flatMap wordBytes ++ rest) = ws ++ toWords rest := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.flatMap_cons, wordBytes, List.cons_append, List.nil_append,
      toWords, ih h.2, List.cons.injEq, and_true, UInt8.toNat_ofNat']
    omega

theorem ofNat_eq {n w : Nat} {x : BitVec n} (h : w % 2 ^ n = x.toNat) : BitVec.ofNat n w = x :=
  BitVec.eq_of_toNat_eq (by simpa using h)

/-- An operand is read back from its fields and extension words. -/
theorem decodeEa_of {e : Ea} {sz sz' : Size} {m r : Nat} (hf : e.fits sz = true)
    (hm : m = e.mode) (hr : r = e.reg) (hs : sz' = sz) (ws : List Nat) :
    decodeEa m r sz' (e.ext sz ++ ws) = some (e, ws) := by
  subst hm hr; rw [hs]
  cases e with
  | idx n x d =>
    obtain ⟨a, r, l, sc⟩ := x
    simp only [Ea.mode, Ea.reg, Ea.ext, decodeEa, Xn.word, rg, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    simp
    have := a.toNat_le; have := l.toNat_le; have := r.isLt; have := sc.isLt; have := d.isLt
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> first
      | (refine ofNat_eq ?_; simp only [Nat.reducePow]; omega)
      | (cases a <;> cases l <;> simp <;> omega)
  | abs a => simp [Ea.mode, Ea.reg, Ea.ext, decodeEa]; exact ofNat_eq (by omega)
  | imm v =>
    simp only [Ea.fits, decide_eq_true_eq] at hf
    cases sz <;> simp [Ea.mode, Ea.reg, Ea.ext, decodeEa, Size.bytes] at hf ⊢ <;>
      exact ofNat_eq (by omega)
  | _ => simp [Ea.mode, Ea.reg, Ea.ext, decodeEa]

theorem decodeDisp_of {d : Disp} (hv : d.valid = true) {b : Nat} (hb : b = d.enc.1)
    (ws : List Nat) : decodeDisp b (d.enc.2 ++ ws) = some d := by
  subst hb
  cases d with
  | b x =>
    simp only [Disp.valid, Bool.and_eq_true, bne_iff_ne, ne_eq, ← BitVec.toNat_inj] at hv
    simp only [Disp.enc, decodeDisp]
    simp only [BitVec.reduceToNat] at hv
    simp [hv.1, hv.2]
  | w x => simp [Disp.enc, decodeDisp]
  | l x => simp [Disp.enc, decodeDisp]; exact ofNat_eq (by omega)

theorem Size.ofMoveBits_of_eq {x : Nat} {o : Size} (h : x = o.moveBits) : ofMoveBits x = o := by
  subst h; simp
theorem Size.ofBits_of_eq {x : Nat} {o : Size} (h : x = o.bits) : ofBits x = o := by subst h; simp
theorem Cond.ofBits_of_eq {x : Nat} {o : Cond} (h : x = o.bits) : ofBits x = o := by subst h; simp
theorem AluOp.ofImmBits_of_eq {x : Nat} {o : AluOp} (h : x = o.immBits) : ofImmBits x = o := by
  subst h; simp
theorem ShOp.ofBits_of_eq {x : Nat} {o : ShOp} (h : x = o.bits) : ofBits x = o := by subst h; simp
theorem Cond.bits_ne_one {c : Cond} (h : (c != .f) = true) : c.bits ≠ 1 := by
  cases c <;> simp_all [Cond.bits]

/-- The side conditions of the rewrites in `parse_tac`. -/
scoped macro "parse_disch" : tactic => `(tactic| first
  | with_reducible rfl | omega | assumption
  | (with_reducible refine Size.ofMoveBits_of_eq ?_; omega)
  | (with_reducible refine Size.ofBits_of_eq ?_; omega))

/-- Decide the dispatch of `parse` on the operation word, which the context describes, with
`omega`, read back the operands and compare the fields. -/
scoped macro "parse_core" : tactic => `(tactic| (
  try simp only [Nat.reducePow] at *
  simp only [parse, extWords, List.append_assoc, List.cons_append, List.nil_append]
  simp (disch := parse_disch) only [reduceCtorEq, ↓reduceIte, ite_eq_left, ite_eq_right,
    decodeEa_of, decodeDisp_of, Option.map_some, Option.bind_some]
  try simp only [Bool.toNat_true, Bool.toNat_false, Option.some.injEq, Instr.move.injEq,
    Instr.movea.injEq, Instr.moveq.injEq,
    Instr.lea.injEq, Instr.alu.injEq, Instr.aluImm.injEq, Instr.addq.injEq, Instr.addx.injEq,
    Instr.neg.injEq, Instr.not.injEq, Instr.swap.injEq, Instr.shImm.injEq, Instr.shReg.injEq,
    Instr.mul.injEq, Instr.divu.injEq, Instr.ext.injEq, Instr.tst.injEq, Instr.scc.injEq,
    Instr.bcc.injEq, Instr.bsr.injEq, Instr.jsr.injEq, Instr.jmp.injEq, Instr.link.injEq,
    Instr.unlk.injEq, Ea.dr.injEq, Ea.ar.injEq, true_and, and_true]
  all_goals (try and_intros)
  all_goals first
    | with_reducible rfl
    | (with_reducible refine ofNat_eq ?_; simp only [Nat.reducePow]; omega)
    | (with_reducible refine Size.ofMoveBits_of_eq ?_; omega)
    | (with_reducible refine Size.ofBits_of_eq ?_; omega)
    | (with_reducible refine Cond.ofBits_of_eq ?_; omega)
    | (with_reducible refine AluOp.ofImmBits_of_eq ?_; omega)
    | (with_reducible refine ShOp.ofBits_of_eq ?_; simp only [ShOp.bits]; omega)
    | (apply decide_eq_true; omega)
    | (apply decide_eq_false; omega)))

/-- Name the operation word `w` of the goal, given as a sum of fields, and read it back. The
optional name is a definition to unfold in the sum, the field value of an enumeration that the
proof has split into its constructors. -/
scoped syntax "parse_tac" (" unfolding " ident)? : tactic
macro_rules
  | `(tactic| parse_tac) => `(tactic| (
    simp only [words, List.cons_append]
    generalize hw : opword _ = w
    simp only [opword, Ea.field, Bool.toNat_true, Bool.toNat_false, Ea.mode_dr, Ea.mode_ar,
      Ea.reg_dr, Ea.reg_ar] at hw
    parse_core))
  | `(tactic| parse_tac unfolding $t:ident) => `(tactic| (
    simp only [words, List.cons_append]
    generalize hw : opword _ = w
    simp only [opword, Ea.field, Bool.toNat_true, Bool.toNat_false, Ea.mode_dr, Ea.mode_ar,
      Ea.reg_dr, Ea.reg_ar, $t:ident] at hw
    parse_core))

theorem parse_move (sz : Size) (s d : Ea) (hv : (Instr.move sz s d).valid = true) (ws : List Nat) :
    parse (words (.move sz s d) ++ ws) = some (.move sz s d) := by
  have := sz.moveBits_le; have := s.mode_lt; have := s.reg_lt; have := d.mode_lt; have := d.reg_lt
  simp only [Instr.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨hs, -⟩, hd⟩ := hv
  have hd1 : d.mode ≠ 1 := by cases d <;> simp_all [Ea.mode, Ea.dataAlt]
  have hdf : d.fits sz = true := by cases d <;> simp_all [Ea.fits, Ea.dataAlt]
  parse_tac

theorem Ea.control_mode {e : Ea} (h : e.control = true) : e.mode ≠ 0 ∧ e.mode ≠ 1 ∧ e.fits .l := by
  cases e <;> simp_all [Ea.mode, Ea.control, Ea.fits]
theorem Ea.data_mode {e : Ea} (h : e.data = true) : e.mode ≠ 1 ∧ e.fits .l := by
  cases e <;> simp_all [Ea.mode, Ea.data, Ea.fits] <;> exact BitVec.isLt _

theorem parse_movea (sz : Size) (s : Ea) (a : Reg) (hv : (Instr.movea sz s a).valid = true)
    (ws : List Nat) : parse (words (.movea sz s a) ++ ws) = some (.movea sz s a) := by
  have := sz.moveBits_le; have := s.mode_lt; have := s.reg_lt; have := a.isLt
  simp only [Instr.valid, Bool.and_eq_true] at hv
  obtain ⟨-, hs⟩ := hv
  parse_tac

theorem parse_lea (s : Ea) (a : Reg) (hv : (Instr.lea s a).valid = true) (ws : List Nat) :
    parse (words (.lea s a) ++ ws) = some (.lea s a) := by
  have := s.mode_lt; have := s.reg_lt; have := a.isLt
  obtain ⟨h0, h1, hs⟩ := Ea.control_mode hv
  parse_tac

theorem parse_jsr (s : Ea) (hv : (Instr.jsr s).valid = true) (ws : List Nat) :
    parse (words (.jsr s) ++ ws) = some (.jsr s) ∧ parse (words (.jmp s) ++ ws) = some (.jmp s) := by
  have := s.mode_lt; have := s.reg_lt
  obtain ⟨h0, h1, hs⟩ := Ea.control_mode hv
  constructor <;> parse_tac

theorem parse_alu (op : AluOp) (s : Ea) (d : Reg) (hv : (Instr.alu op s d).valid = true)
    (ws : List Nat) : parse (words (.alu op s d) ++ ws) = some (.alu op s d) := by
  have := s.mode_lt; have := s.reg_lt; have := d.isLt
  cases op
  case eor =>
    obtain ⟨n, rfl⟩ : ∃ n, s = .dr n := by cases s <;> simp_all [Instr.valid, Ea.isDr]
    have := n.isLt
    parse_tac
  all_goals
    have hs : s.fits .l := by cases s <;> simp_all [Instr.valid, Ea.isImm, Ea.fits]
    parse_tac unfolding AluOp.bits

theorem parse_mul (sg : Bool) (s : Ea) (d : Reg) (hv : (Instr.mul sg s d).valid = true)
    (ws : List Nat) : parse (words (.mul sg s d) ++ ws) = some (.mul sg s d) ∧
      parse (words (.divu s d) ++ ws) = some (.divu s d) := by
  have := s.mode_lt; have := s.reg_lt; have := d.isLt
  obtain ⟨h1, hs⟩ := Ea.data_mode hv
  cases sg <;> constructor <;> parse_tac

theorem parse_tst (sz : Size) (s : Ea) (hv : (Instr.tst sz s).valid = true) (ws : List Nat) :
    parse (words (.tst sz s) ++ ws) = some (.tst sz s) := by
  have := s.mode_lt; have := s.reg_lt; have := sz.bits_le
  have hs : s.fits sz := by cases s <;> simp_all [Instr.valid, Ea.dataAlt, Ea.fits]
  parse_tac

theorem parse_addq (sub : Bool) (q : BitVec 3) (d : Ea) (hv : (Instr.addq sub q d).valid = true)
    (ws : List Nat) : parse (words (.addq sub q d) ++ ws) = some (.addq sub q d) := by
  have := d.mode_lt; have := d.reg_lt; have := q.isLt
  have hd : d.fits .l := by cases d <;> simp_all [Instr.valid, Ea.isDr, Ea.data, Ea.fits]
  cases sub <;> parse_tac

theorem parse_bcc (c : Cond) (d : Disp) (hv : (Instr.bcc c d).valid = true) (ws : List Nat) :
    parse (words (.bcc c d) ++ ws) = some (.bcc c d) := by
  simp only [Instr.valid, Bool.and_eq_true] at hv
  have := Cond.bits_ne_one hv.1; have hd := hv.2; have := c.bits_lt; have := d.enc1_lt
  parse_tac

theorem parse_bsr (d : Disp) (hv : (Instr.bsr d).valid = true) (ws : List Nat) :
    parse (words (.bsr d) ++ ws) = some (.bsr d) := by
  have hd : d.valid = true := hv
  have := d.enc1_lt
  parse_tac

set_option maxHeartbeats 2000000 in
/-- The parser recovers every valid instruction from its words. -/
theorem parse_words (i : Instr) (hv : i.valid = true) (ws : List Nat) :
    parse (words i ++ ws) = some i := by
  cases i
  case move => exact parse_move _ _ _ hv ws
  case movea => exact parse_movea _ _ _ hv ws
  case lea => exact parse_lea _ _ hv ws
  case alu => exact parse_alu _ _ _ hv ws
  case addq => exact parse_addq _ _ _ hv ws
  case mul => exact (parse_mul _ _ _ hv ws).1
  case divu s d => exact (parse_mul false s d hv ws).2
  case tst => exact parse_tst _ _ hv ws
  case bcc => exact parse_bcc _ _ hv ws
  case bsr => exact parse_bsr _ hv ws
  case jsr => exact (parse_jsr _ hv ws).1
  case jmp s => exact (parse_jsr s hv ws).2
  case moveq d v => have := d.isLt; have := v.isLt; parse_tac
  case aluImm op v d => have := d.isLt; have := v.isLt; have := op.immBits_le; parse_tac
  case addx sub s d => have := d.isLt; have := s.isLt; cases sub <;> parse_tac
  case neg d | not d | swap d | unlk d => have := d.isLt; parse_tac
  case shImm op q d | shReg op q d => have := d.isLt; have := q.isLt; cases op <;> parse_tac unfolding ShOp.bits
  case ext k d => have := d.isLt; cases k <;> parse_tac unfolding ExtK.bits
  case scc c d => have := d.isLt; have := c.bits_lt; parse_tac
  case link a d =>
    simp only [Instr.valid, bne_iff_ne, ne_eq, ← BitVec.toNat_inj] at hv
    have := a.isLt; parse_tac
  case rts | trap => parse_tac

@[simp] theorem bytes_length (i : Instr) : (bytes i).length = 2 * (words i).length := by
  simp only [bytes]
  induction words i with
  | nil => rfl
  | cons w ws ih => simp only [List.flatMap_cons, List.length_append, ih, wordBytes]; simp; omega

/-- Decoding inverts encoding, for every valid instruction and any trailing bytes. -/
theorem decode_encode {i : Instr} (hv : i.valid = true) (rest : List UInt8) :
    decode (bytes i ++ rest) = some (i, (bytes i).length) := by
  rw [bytes_length]
  simp only [decode, bytes, toWords_append _ (words_lt i), parse_words i hv, Option.bind_some,
    hv, List.take_left', Bool.true_and, beq_self_eq_true, ite_true]

/-- A decoded instruction uses at least one word of the available bytes. -/
theorem decode_length {bs : List UInt8} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    0 < n ∧ n ≤ bs.length := by
  simp only [decode, Option.bind_eq_some_iff] at h
  obtain ⟨j, -, h⟩ := h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have h1 := congrArg List.length hc.2
    have h2 := toWords_length bs
    simp only [List.length_take, words, List.length_cons] at h1 ⊢
    omega
  · cases h

end Millipede.M68k
