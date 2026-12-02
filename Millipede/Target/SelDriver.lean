module

public import Millipede.Compile.Asm
public import Millipede.Compile.Lin
public import Millipede.RegAlloc.Lock

@[expose] public section

/-!
# The selection driver

Every backend selects a Lin program the same way. Each function `i` becomes an Asm function
named `fnSym i`, whose entry sequence sets up its frame and whose block `pc` is the code of Lin
instruction `pc`. The data items the blocks need are collected, and the data region becomes the
zero-initialised writable region `mp_mem`. An ISA supplies a `Selector`, which gives the block of
one Lin instruction, the entry sequence and the functions it can select. `select_spec` describes
what `select D P` produces, and both ISAs' selections are instances of it. The blocks of jumps
and of branches on comparisons are built the same way on every ISA from the pieces in `BrOps`.
-/

namespace Millipede.Sel

/-- The symbol of Lin function number `i`. -/
def fnSym (i : Nat) : String := "mp_f" ++ toString i

/-- The symbol of the constant buffer of the extern call at position `pc` of function `i`. -/
def dataSym (i pc : Nat) : String := "mp_d" ++ toString i ++ "_" ++ toString pc

/-- The symbol of the data region, the `M` bytes of a Lin program with `mem = M`. -/
def memSym : String := "mp_mem"

/-- What an ISA supplies to the driver. -/
structure Selector (A : Asm.Arch) where
  /-- The block of the Lin instruction at position `pc` of function `i`, whose code is `fn`, and
  its data. -/
  instr : Lin.Prog → Nat → Nat → Lin.Fn → Lin.Instr →
    Except String (List A.SInstr × List (String × List UInt8))
  /-- The entry sequence of a function. -/
  entry : Lin.Fn → List A.SInstr
  /-- The functions the ISA can select, within its limits on frames and returned words. -/
  fnOk : Lin.Fn → Bool
  /-- Functions and zero-initialised regions of the platform that every selected program
  contains after its own, such as a routine that makes system calls through library code and
  the region where it saves registers. -/
  extraFns : List (Asm.Fn A) := []
  extraBss : List (String × Nat) := []

variable {A : Asm.Arch} (D : Selector A)

/-- Selects the blocks of a code list starting at position `pc`, by structural recursion on the
code. -/
def selCode (P : Lin.Prog) (i : Nat) (fn : Lin.Fn) :
    Nat → List Lin.Instr → Except String (List (List A.SInstr) × List (String × List UInt8))
  | _, [] => .ok ([], [])
  | pc, ins :: rest => do
    let (b, d) ← D.instr P i pc fn ins
    let (bs, ds) ← selCode P i fn (pc + 1) rest
    pure (b :: bs, d ++ ds)

/-- Selects function number `i`. A function with code must select to code of positive size, so
that its address is its own and no other function's. -/
def selFn (P : Lin.Prog) (i : Nat) (fn : Lin.Fn) :
    Except String (Asm.Fn A × List (String × List UInt8)) :=
  if D.fnOk fn then do
    let (bs, ds) ← selCode D P i fn 0 fn.code
    if fn.code.isEmpty || 0 < Asm.seqSize A (D.entry fn ++ bs.flatten) then
      pure (⟨fnSym i, D.entry fn, bs⟩, ds)
    else .error ("select: no instructions for " ++ fn.name)
  else .error ("select: frame or return too large in " ++ fn.name)

/-- Selects the functions from number `i` on, by structural recursion on the list. -/
def selFns (P : Lin.Prog) :
    Nat → List Lin.Fn → Except String (List (Asm.Fn A) × List (String × List UInt8))
  | _, [] => .ok ([], [])
  | i, fn :: fs => do
    let (f, d) ← selFn D P i fn
    let (rest, ds) ← selFns P (i + 1) fs
    pure (f :: rest, d ++ ds)

/-- Instruction selection with the selector `D`. -/
def select (P : Lin.Prog) : Except String (Asm.Prog A) := do
  if P.main < P.funs.length then
    let (fs, ds) ← selFns D P 0 P.funs
    pure ⟨fs ++ D.extraFns, ds, P.main, (memSym, P.mem) :: D.extraBss⟩
  else .error "select: no main function"

/-- Two selectors that give the same blocks for the functions of `P` and agree on entry sequences
and selectable functions select `P` alike, which lets compiled code select with a selector that
reads tables built once for `P`. -/
theorem select_congr {D D' : Selector A} {P : Lin.Prog}
    (hi : ∀ i fn, P.funs[i]? = some fn → ∀ pc ins, D.instr P i pc fn ins = D'.instr P i pc fn ins)
    (he : D.entry = D'.entry) (hf : D.fnOk = D'.fnOk) (hx : D.extraFns = D'.extraFns)
    (hb : D.extraBss = D'.extraBss) : select D P = select D' P := by
  have hc : ∀ i fn, (∀ pc ins, D.instr P i pc fn ins = D'.instr P i pc fn ins) →
      ∀ pc code, selCode D P i fn pc code = selCode D' P i fn pc code := by
    intro i fn h pc code
    induction code generalizing pc with
    | nil => rfl
    | cons ins rest ih => simp only [selCode, h, ih]
  have hs : ∀ i fs, (∀ k fn, fs[k]? = some fn → ∀ pc ins,
      D.instr P (i + k) pc fn ins = D'.instr P (i + k) pc fn ins) →
      selFns D P i fs = selFns D' P i fs := by
    intro i fs h
    induction fs generalizing i with
    | nil => rfl
    | cons fn fs ih =>
      have h0 := hc i fn (h 0 fn rfl)
      have h1 := ih (i + 1) fun k fn' hk => by
        rw [show i + 1 + k = i + (k + 1) by omega]; exact h (k + 1) fn' hk
      simp only [selFns, selFn, he, hf, h0, h1]
  simp only [select]
  rw [hs 0 P.funs (fun k fn hk => by rw [Nat.zero_add]; exact hi k fn hk), hx, hb]

/-! ## The shape of selected code -/

variable {D} {P : Lin.Prog}

theorem selCode_spec {i : Nat} {fn : Lin.Fn} : ∀ (code : List Lin.Instr) (pc0 : Nat)
    (bs : List (List A.SInstr)) (ds : List (String × List UInt8)),
    selCode D P i fn pc0 code = .ok (bs, ds) → bs.length = code.length ∧
      ∀ k ins, code[k]? = some ins → ∃ b d, bs[k]? = some b ∧
        D.instr P i (pc0 + k) fn ins = .ok (b, d) ∧ ∀ x ∈ d, x ∈ ds
  | [], _, bs, ds, h => by cases h; exact ⟨rfl, fun k ins h => by simp at h⟩
  | ins :: code, pc0, bs, ds, h => by
    simp only [selCode, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨b, d⟩ := p
      split at h
      · cases h
      · rename_i q hq
        obtain ⟨bs', ds'⟩ := q
        cases h
        obtain ⟨hl, hk⟩ := selCode_spec code (pc0 + 1) bs' ds' hq
        refine ⟨by simp [hl], fun k ins' hk' => ?_⟩
        cases k with
        | zero =>
          cases hk'
          exact ⟨b, d, rfl, by simpa using hp, fun x hx => List.mem_append_left _ hx⟩
        | succ k =>
          obtain ⟨b', d', h1, h2, h3⟩ := hk k ins' (by simpa using hk')
          refine ⟨b', d', by simpa using h1,
            (by rw [show pc0 + (k + 1) = pc0 + 1 + k by omega]; exact h2),
            fun x hx => List.mem_append_right _ (h3 x hx)⟩

variable (D) in
/-- What `select` produced for function `i`. -/
structure SelFn (P : Lin.Prog) (i : Nat) (fn : Lin.Fn) (f : Asm.Fn A)
    (ds : List (String × List UInt8)) : Prop where
  ok : D.fnOk fn = true
  name : f.name = fnSym i
  entry : f.entry = D.entry fn
  code : ∃ d, selCode D P i fn 0 fn.code = .ok (f.blocks, d) ∧ ∀ x ∈ d, x ∈ ds
  /-- a function with code has code of positive size -/
  size : fn.code ≠ [] → 0 < Asm.seqSize A f.code

theorem selFns_spec : ∀ (fs : List Lin.Fn) (i0 : Nat) (afs : List (Asm.Fn A))
    (ds : List (String × List UInt8)), selFns D P i0 fs = .ok (afs, ds) →
    afs.length = fs.length ∧
      ∀ k fn, fs[k]? = some fn → ∃ f, afs[k]? = some f ∧ SelFn D P (i0 + k) fn f ds
  | [], _, afs, ds, h => by cases h; exact ⟨rfl, fun k fn h => by simp at h⟩
  | fn :: fs, i0, afs, ds, h => by
    simp only [selFns, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨f, d⟩ := p
      split at h
      · cases h
      · rename_i q hq
        obtain ⟨rest, ds'⟩ := q
        cases h
        obtain ⟨hl, hk⟩ := selFns_spec fs (i0 + 1) rest ds' hq
        refine ⟨by simp [hl], fun k fn' hk' => ?_⟩
        cases k with
        | zero =>
          cases hk'
          simp only [selFn] at hp
          split at hp
          · rename_i hok
            simp only [bind, Except.bind] at hp
            split at hp
            · cases hp
            · rename_i r hr
              obtain ⟨bs, d'⟩ := r
              split at hp
              · rename_i hsz
                cases hp
                exact ⟨_, rfl, ⟨hok, by simp, rfl, ⟨d', by simpa using hr,
                  fun x hx => List.mem_append_left _ hx⟩, fun hc => by
                    simpa [hc, Asm.Fn.code] using hsz⟩⟩
              · cases hp
          · cases hp
        | succ k =>
          obtain ⟨f', h1, h2⟩ := hk k fn' (by simpa using hk')
          refine ⟨f', by simpa using h1, ?_⟩
          rw [show i0 + (k + 1) = i0 + 1 + k by omega]
          exact ⟨h2.ok, h2.name, h2.entry, h2.code.elim fun d' ⟨hc, hd⟩ =>
            ⟨d', hc, fun x hx => List.mem_append_right _ (hd x hx)⟩, h2.size⟩

/-- `select` keeps `main` and its index, and produces one Asm function for each Lin function,
as `SelFn` describes, followed by the selector's extra functions. -/
theorem select_spec {AP : Asm.Prog A} (h : select D P = .ok AP) :
    AP.main = P.main ∧ P.main < P.funs.length ∧ AP.funs.length = P.funs.length + D.extraFns.length ∧
      (∀ k fn, P.funs[k]? = some fn → ∃ f, AP.funs[k]? = some f ∧ SelFn D P k fn f AP.data) ∧
      ∀ g ∈ D.extraFns, g ∈ AP.funs := by
  simp only [select, bind, Except.bind] at h
  split at h
  · rename_i hm
    split at h
    · cases h
    · rename_i q hq
      obtain ⟨fs, ds⟩ := q
      cases h
      obtain ⟨hl, hk⟩ := selFns_spec P.funs 0 fs ds hq
      refine ⟨rfl, hm, by simp [hl], fun k fn h => ?_, fun g hg => List.mem_append_right _ hg⟩
      obtain ⟨f, hf, hs⟩ := hk k fn h
      have hlt : k < fs.length := by
        rcases Nat.lt_or_ge k fs.length with h' | h'
        · exact h'
        · simp [List.getElem?_eq_none h'] at hf
      exact ⟨f, by simpa [List.getElem?_append_left hlt] using hf, by simpa using hs⟩
  · cases h

/-- The writable regions of `select`'s output are the data region and the selector's extra
regions. -/
theorem select_bss {AP : Asm.Prog A} (h : select D P = .ok AP) :
    AP.bss = (memSym, P.mem) :: D.extraBss := by
  simp only [select, bind, Except.bind] at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h

/-! ## Falling back to fewer register locations -/

section Fallback

variable {α F : Type} (sel : Nat → Nat → Lin.Prog → F → Except String α)

/-- The numbers of preserved and caller-saved register locations used for `P`: `(k, c)`, or
`(k, 0)` when the selector `sel` refuses that, or `(0, 0)` when it refuses both. The Linux backends
select at `(k, c)` only and refuse the program otherwise. -/
def kcUsed (k c : Nat) (P : Lin.Prog) (mb : F) : Nat × Nat :=
  match sel k c P mb with
  | .ok _ => (k, c)
  | .error _ => match sel k 0 P mb with
    | .ok _ => (k, 0)
    | .error _ => (0, 0)

/-- The selection that `compile` runs, which is `sel` at `kcUsed sel k c P`. -/
def selectFb (k c : Nat) (P : Lin.Prog) (mb : F) : Except String α :=
  sel (kcUsed sel k c P mb).1 (kcUsed sel k c P mb).2 P mb

/-- `selectFb` together with `kcUsed`, with each selection run once. -/
def selKc (k c : Nat) (P : Lin.Prog) (mb : F) : Except String α × (Nat × Nat) :=
  match sel k c P mb with
  | .ok A => (.ok A, (k, c))
  | .error _ => match sel k 0 P mb with
    | .ok A => (.ok A, (k, 0))
    | .error _ => (sel 0 0 P mb, (0, 0))

theorem selKc_eq (k c : Nat) (P : Lin.Prog) (mb : F) :
    selKc sel k c P mb = (selectFb sel k c P mb, kcUsed sel k c P mb) := by
  unfold selKc selectFb kcUsed
  split
  · rename_i A h; simp [h]
  · split
    · rename_i A h; simp [h]
    · rfl

theorem kcUsed_le (k c : Nat) (P : Lin.Prog) (mb : F) :
    (kcUsed sel k c P mb).1 ≤ k ∧ (kcUsed sel k c P mb).2 ≤ c := by
  unfold kcUsed; split
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · split <;> exact ⟨by omega, by omega⟩

theorem kcUsed_of_ok {k c : Nat} {P : Lin.Prog} {mb : F} (h : (sel k c P mb).isOk = true) :
    kcUsed sel k c P mb = (k, c) := by
  unfold kcUsed; split
  · rfl
  · rename_i e he; rw [he] at h; cases h

end Fallback

/-! ## Branches -/

/-- The pieces of an ISA's code for jumps and for branches on comparisons. `src r o` puts operand
`o` into some register by way of `r`, as `Ops.src` does, and `op` embeds an instruction without
references. A comparison of register `r` with an operand, by `op` and the other way round when
`swap`, is `cmpI` with an immediate where the ISA has a form for it and otherwise `cmpR` with the
operand put into a register by way of `r1`. After that code, the instructions `br swap op r o l`
jump to label `l` exactly when the comparison fails. `cmpR` is `none` for an operation that is not a
comparison the ISA branches on, and `jmp l` jumps to label `l`. -/
structure BrOps (A : Asm.Arch) (Reg : Type) where
  r0 : Reg
  r1 : Reg
  op : A.isa.Instr → A.SInstr
  src : Reg → Flat.Operand → List A.isa.Instr × Reg
  cmpI : Bool → Flat.BinOp → Reg → UInt64 → Option (List A.isa.Instr)
  cmpR : Bool → Flat.BinOp → Reg → Reg → Option (List A.isa.Instr)
  br : Bool → Flat.BinOp → Reg → Flat.Operand → Nat → List A.SInstr
  jmp : Nat → A.SInstr

namespace BrOps

variable {Reg : Type} (B : BrOps A Reg)

/-- The code of the comparison of register `r` with operand `o`: the immediate form where there is
one, and otherwise `o` in some register and `cmpR`. -/
def cmpWith (swap : Bool) (op : Flat.BinOp) (r : Reg) : Flat.Operand → Option (List A.isa.Instr)
  | .imm w => match B.cmpI swap op r w with
    | some c => some c
    | none => (B.cmpR swap op r (B.src B.r1 (.imm w)).2).map ((B.src B.r1 (.imm w)).1 ++ ·)
  | o => (B.cmpR swap op r (B.src B.r1 o).2).map ((B.src B.r1 o).1 ++ ·)

/-- The code of comparison `q` and a branch to label `l` when it fails. It compares `a` with `b`,
or `b` with `a` when only `a` is an immediate (`Lin.Cmp.swap`), so that the immediate is the
instruction's operand. -/
def brIs (q : Lin.Cmp) (l : Nat) : Option (List A.SInstr) :=
  let n := if q.swap then q.b else q.a
  let m := if q.swap then q.a else q.b
  (B.cmpWith q.swap q.op (B.src B.r0 n).2 m).map fun c =>
    ((B.src B.r0 n).1 ++ c).map B.op ++ B.br q.swap q.op (B.src B.r0 n).2 m l

/-- The code of the comparisons `qs` of a `jcmp` to `l`: each comparison and a branch to `l` when
it fails. -/
def jcmpIs (l : Nat) : List Lin.Cmp → Option (List A.SInstr)
  | [] => some []
  | q :: qs => (B.brIs q l).bind fun b => (jcmpIs l qs).map (b ++ ·)

/-- The block of `jmp l`, which is empty when the jump is `silent`. -/
def jmpBlock (silent : Bool) (l : Nat) : Except String (List A.SInstr × List (String × List UInt8)) :=
  if silent then .ok ([], []) else .ok ([B.jmp l], [])

/-- The block of `jcmp cs l`, which is empty when the branch is `silent`. -/
def jcmpBlock (silent : Bool) (cs : List Lin.Cmp) (l : Nat) :
    Except String (List A.SInstr × List (String × List UInt8)) :=
  if silent then .ok ([], []) else
  match cs, B.jcmpIs l cs with
  | _ :: _, some b => .ok (b, [])
  | _, _ => .error "select: a branch on no comparison or on an operation that is not one"

theorem jcmpBlock_ok {cs : List Lin.Cmp} {l : Nat} {b : List A.SInstr}
    {d : List (String × List UInt8)} (h : B.jcmpBlock false cs l = .ok (b, d)) :
    cs ≠ [] ∧ B.jcmpIs l cs = some b := by
  simp only [jcmpBlock, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h; exact ⟨List.cons_ne_nil _ _, ‹_›⟩
  · cases h

/-- A map of the symbolic instructions that keeps every embedded instruction and every branch
keeps the code of a `jcmp`. -/
theorem jcmpIs_map {g : A.SInstr → A.SInstr} (hop : ∀ i, g (B.op i) = B.op i)
    (hbr : ∀ swap op r o l, (B.br swap op r o l).map g = B.br swap op r o l) (l : Nat) :
    ∀ cs, (B.jcmpIs l cs).map (·.map g) = B.jcmpIs l cs
  | [] => rfl
  | q :: qs => by
    have ih := jcmpIs_map hop hbr l qs
    have hc : g ∘ B.op = B.op := funext hop
    simp only [jcmpIs, brIs]
    cases B.cmpWith _ _ _ _ with
    | none => rfl
    | some c =>
      revert ih
      cases B.jcmpIs l qs <;> simp [hc, hbr]

end BrOps

end Millipede.Sel
