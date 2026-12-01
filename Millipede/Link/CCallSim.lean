module

public import Millipede.Link.CCall

@[expose] public section

/-!
# A call of a C function, as a case of the backend's simulation

The block that the x64 backend selects for a call of a C function moves the call's argument words
into the System V registers as one parallel move, calls the function's symbol and stores the
result from `rax` into the call's destination. The function's code meets its signature with a
meaning that conforms, as `CAbi` assumes, so the call returns with the callee-saved registers and
the stack pointer as they were, with the bytes outside its output buffers and its stack as they
were, and with the meaning's result word, bytes and world. `CCallSim.Statement` states the
simulation case: from a machine state related to a Lin state at the call, the block and the
callee run to a state related, up to the locations the call destroys, to the Lin state after the
call with the meaning's outcome, or both halt with the meaning's world.

## Theorem map

- `cCallBlock_inv` says that the block of a call whose arguments have C kinds is the sequentialised
  parallel move `cMoves` of its operands, the call of the symbol and the store of `rax`, at any
  position, and `counts_cCall` that the call's instruction count is the block's length.
- `par_cMoves_arg` and `par_cMoves_other` say what the parallel move puts in each register, and
  `run_cMoves` runs the moves from a related machine state, putting operand `i` in argument
  register `i` and keeping every register outside the argument registers and `r10`.
- `ccallSim` proves `CCallSim.Statement`. It runs the moves by `run_cMoves`, the call by
  `step_callSym_bytes`, the callee by its `Spec` from the entry it builds, and the store of the
  result by `Sel.Ops.sim_set`, which also rebuilds the relation; `kill_cCall` says that the call
  destroys every caller-saved location, and `preg_not_cArg` that the moves keep the preserved
  registers.

The meaning reads the machine's region base at the call and its memory at the callee's entry, which
may differ from the Lin state's outside the data region, because C code reads memory that Lin does not model, such as its
own statics.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-! ## The block of a C call -/

/-- A call of kinds `ks` has `cWords ks` argument operands. -/
theorem cOps_length : ∀ (args : List Flat.ExtArg) (ks : List CKind), cKinds args = some ks →
    (cOps args).length = cWords ks
  | [], _, h => by cases h; rfl
  | .word _ :: as, ks, h | .mem _ _ :: as, ks, h | .outMem _ _ :: as, ks, h => by
    simp only [cKinds, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp [cOps, cWords, cOps_length as ks' h']
  | .bytes _ :: _, _, h | .out _ :: _, _, h => by cases h

/-- The parallel move of a C call's argument operands `os` into the System V argument registers. -/
def cMoves (k c : Nat) (os : List Flat.Operand) :
    List (Millipede.X64.Place × Millipede.X64.Place) :=
  (Millipede.X64.cArgRegs.zip os).map fun p => (.inl p.1, Millipede.X64.place k c p.2)

/-- A `filterMap` over registers zipped with operand words is one over the operands. -/
theorem filterMap_zip_op {β : Type} (g : Reg × Millipede.X64.CWord → Option β)
    (h : Reg → Flat.Operand → Option β) (hg : ∀ r o, g (r, .op o) = h r o) :
    ∀ (rs : List Reg) (os : List Flat.Operand),
      (rs.zip (os.map .op)).filterMap g = (rs.zip os).filterMap fun p => h p.1 p.2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, o :: os => by simp [List.filterMap_cons, hg, filterMap_zip_op g h hg rs os]

theorem cMoves_eq (k c : Nat) (os : List Flat.Operand) :
    (Millipede.X64.cArgRegs.zip os).filterMap
      (fun p => some ((.inl p.1 : Millipede.X64.Place), Millipede.X64.place k c p.2)) = cMoves k c os := by
  rw [cMoves, ← List.filterMap_eq_map]; rfl

/-- The block of a C call whose arguments have C kinds is the sequentialised parallel move of its
operands into the argument registers, the call of the symbol and the store of `rax`; it does not
depend on the call's position. -/
theorem cCallBlock_inv {k c i pc : Nat} {sym : String} {x : Nat} {args : List Flat.ExtArg}
    {ks : List CKind} (hk : cKinds args = some ks) {b : List Millipede.X64.SI}
    {items : List (String × List UInt8)}
    (h : Millipede.X64.cCallBlock k c i pc sym x args = .ok (b, items)) :
    (cOps args).length ≤ 6 ∧ items = [] ∧ ∃ ms, Sel.PMove.seq (.inl .r10) 16 (cMoves k c (cOps args)) = some ms ∧
      b = Millipede.X64.ops (ms.flatMap (Millipede.X64.emit k c)) ++
        .call (.sym sym) :: Millipede.X64.ops (Millipede.X64.stTo k c x .rax) ∧
      ∀ i' pc', Millipede.X64.cCallBlock k c i' pc' sym x args = .ok (b, items) := by
  -- every argument word is an operand, so the moves are `cMoves` and there is no `lea`
  have hz := filterMap_zip_op (β := Millipede.X64.Place × Millipede.X64.Place)
    (h := fun r o => some (.inl r, Millipede.X64.place k c o))
  have hl := filterMap_zip_op (β := Millipede.X64.SI) (h := fun _ _ => none)
  simp only [Millipede.X64.cCallBlock, cArgsOf_ops _ args ks _ hk, List.length_map] at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h6 hmp _ ms hms
        rw [hz _ (fun _ _ => rfl), cMoves_eq] at hms
        cases h
        refine ⟨Nat.le_of_not_lt h6, rfl, ms, hms, ?_, fun _ _ => ?_⟩
        · rw [hl _ (fun _ _ => rfl)]; simp
        · simp only [h6, hmp, ↓reduceIte, Bool.false_eq_true]

/-- The count of a C call's instructions is the length of its block. -/
theorem counts_cCall {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {P : Lin.Prog}
    {i pc : Nat} {fn : Lin.Fn} {sym : String} {nr : Bool} {d n : Nat} {args : List Flat.ExtArg}
    {ks : List CKind} (hk : cKinds args = some ks) {b : List Millipede.X64.SI}
    {items : List (String × List UInt8)}
    (h : Millipede.X64.selInstr k c mb lvo P i pc fn (.ext sym nr d args (some n)) Compile.cPlat =
      .ok (b, items)) :
    (Millipede.X64.counts k c mb lvo Compile.cPlat).ins P i pc fn (.ext sym nr d args (some n)) =
      b.length := by
  obtain ⟨-, ha, hb⟩ := Millipede.X64.selInstr_cCall h
  have h0 : Millipede.X64.selInstr k c mb none P 0 0 fn (.ext sym nr d args (some n)) Compile.cPlat =
      .ok (b, items) := by
    simp only [Millipede.X64.selInstr, ha]
    exact (cCallBlock_inv hk hb).2.2.choose_spec.2.2 0 0
  show Millipede.X64.instrs k c mb lvo P i pc fn _ Compile.cPlat = _
  simp only [Millipede.X64.instrs, h0]
  rfl

/-! ## The parallel move of the arguments -/

theorem map_fst_zip_take {α β : Type} : ∀ (l₁ : List α) (l₂ : List β),
    (l₁.zip l₂).map Prod.fst = l₁.take l₂.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: as, _ :: bs => by simp [map_fst_zip_take as bs]

theorem cMoves_dst (k c : Nat) (os : List Flat.Operand) :
    (cMoves k c os).map (·.1) = (Millipede.X64.cArgRegs.take os.length).map .inl := by
  simp only [cMoves, List.map_map]
  rw [show ((·.1) ∘ fun p : Reg × Flat.Operand => ((.inl p.1 : Millipede.X64.Place),
      Millipede.X64.place k c p.2)) = (Sum.inl ∘ Prod.fst) from rfl, ← List.map_map,
    map_fst_zip_take]

theorem cMoves_nodup (k c : Nat) (os : List Flat.Operand) : ((cMoves k c os).map (·.1)).Nodup := by
  rw [cMoves_dst]
  exact List.Pairwise.map _ (fun _ _ h e => h (Sum.inl.inj e))
    (List.Pairwise.sublist (List.take_sublist _ _) (by decide : Millipede.X64.cArgRegs.Nodup))

theorem cMoves_ne_r10 (k c : Nat) (os : List Flat.Operand) : ∀ p ∈ cMoves k c os, p.1 ≠ .inl .r10 := by
  intro p hp
  have : p.1 ∈ (cMoves k c os).map (·.1) := List.mem_map_of_mem hp
  rw [cMoves_dst] at this
  obtain ⟨r, hr, he⟩ := List.mem_map.1 this
  rw [← he]; intro e; cases e
  have := List.mem_of_mem_take hr
  simp [Millipede.X64.cArgRegs] at this

/-- The parallel move of a C call puts operand `i` into argument register `i`. -/
theorem par_cMoves_arg {V : Type} (k c : Nat) (os : List Flat.Operand) (f : Millipede.X64.Place → V)
    {i : Nat} (hi : i < os.length) (h6 : os.length ≤ 6) :
    Sel.PMove.par f (cMoves k c os) (.inl (argReg i)) = f (Millipede.X64.place k c os[i]) := by
  refine Sel.PMove.par_of_mem (cMoves_nodup k c os) f ?_
  simp only [cMoves, List.mem_map]
  refine ⟨(argReg i, os[i]), ?_, rfl⟩
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [Millipede.X64.cArgRegs]; omega, ?_⟩
  simp only [List.getElem_zip]
  congr 1
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  | n + 6, _ => omega

/-- The parallel move of a C call leaves every register but the argument registers. -/
theorem par_cMoves_other {V : Type} (k c : Nat) (os : List Flat.Operand) (f : Millipede.X64.Place → V)
    {r : Reg} (hr : r ∉ Millipede.X64.cArgRegs) :
    Sel.PMove.par f (cMoves k c os) (.inl r) = f (.inl r) := by
  refine Sel.PMove.par_of_not f fun q hq => hr ?_
  have : (Sum.inl r : Millipede.X64.Place) ∈ (cMoves k c os).map (·.1) := List.mem_map_of_mem (f := (·.1)) hq
  rw [cMoves_dst] at this
  obtain ⟨r', hr', he⟩ := List.mem_map.1 this
  cases he; exact List.mem_of_mem_take hr'

theorem argReg_ne_r10 (i : Nat) : argReg i ≠ .r10 := by
  unfold argReg; rcases i with _ | _ | _ | _ | _ | _ | _ <;> simp [argRegs]

/-- The argument operands of a well-formed C call lie below the frame. -/
theorem cOps_below {fr : Nat} : ∀ {args : List Flat.ExtArg},
    (∀ o, Flat.ExtArg.word o ∈ args → Lin.OpsBelow [o] fr) →
    (∀ a l, Flat.ExtArg.mem a l ∈ args → Lin.OpsBelow [a, l] fr) →
    (∀ a l, Flat.ExtArg.outMem a l ∈ args → Lin.OpsBelow [a, l] fr) →
    ∀ o ∈ cOps args, Lin.OpsBelow [o] fr
  | [], _, _, _ => by simp [cOps]
  | .word w :: as, h1, h2, h3 | .mem w _ :: as, h1, h2, h3 | .outMem w _ :: as, h1, h2, h3
  | .bytes _ :: as, h1, h2, h3 | .out _ :: as, h1, h2, h3 => by
    have ih := cOps_below (args := as) (fun o h => h1 o (List.mem_cons_of_mem _ h))
      (fun a l h => h2 a l (List.mem_cons_of_mem _ h)) (fun a l h => h3 a l (List.mem_cons_of_mem _ h))
    first
      | (intro o ho; simp only [cOps, List.mem_cons] at ho
         rcases ho with rfl | ho
         · exact h1 _ List.mem_cons_self
         · exact ih o ho)
      | (intro o ho; simp only [cOps, List.mem_cons] at ho
         rcases ho with rfl | rfl | ho
         · have := h2 _ _ List.mem_cons_self; simp_all [Lin.OpsBelow]
         · have := h2 _ _ List.mem_cons_self; simp_all [Lin.OpsBelow]
         · exact ih o ho)
      | (intro o ho; simp only [cOps, List.mem_cons] at ho
         rcases ho with rfl | rfl | ho
         · have := h3 _ _ List.mem_cons_self; simp_all [Lin.OpsBelow]
         · have := h3 _ _ List.mem_cons_self; simp_all [Lin.OpsBelow]
         · exact ih o ho)
      | (intro o ho; simp only [cOps] at ho; exact ih o ho)

open Millipede.X64 in
/-- The moves of a C call's block, from a machine state related to the Lin state, put argument
operand `i` into argument register `i`, keep every register but the argument registers and
`r10`, and leave memory, the world and `rsp` as they were. -/
theorem run_cMoves {k c : Nat} {mb : Sel.Flags} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}
    {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}
    (hk : KC k c) (hsel : SelectedWith k c mb lf P AP Compile.cPlat) {oracle : Oracle}
    {s : Lin.State} {m : MState Regs} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    (hM : Sel.MatchAt (conv k c mb Compile.cPlat bt lf) P AP symTab lo N s m fn f a j)
    (hok : (selector k c mb (lf.live P) Compile.cPlat (Sel.fnSym P.main) P).fnOk fn = true)
    {os : List Flat.Operand} (hos : ∀ o ∈ os, Lin.OpsBelow [o] fn.frame) (h6 : os.length ≤ 6)
    {ms : List (Millipede.X64.Place × Millipede.X64.Place)} (hms : Sel.PMove.seq (.inl .r10) 16 (cMoves k c os) = some ms) :
    ∃ t₁, Sel.runIs (A := arch) linux oracle (ms.flatMap (emit k c)) m = some t₁ ∧
      t₁.mem = m.mem ∧ t₁.world = m.world ∧ t₁.regs.gpr .rsp = m.regs.gpr .rsp ∧
      (∀ i (h : i < os.length), t₁.regs.gpr (argReg i) = os[i].eval s.frame) ∧
      (∀ r, r ∉ cArgRegs → r ≠ .r10 → t₁.regs.gpr r = m.regs.gpr r) ∧
      ∀ i ∈ ms.flatMap (emit k c),
        Sel.StraightC (conv k c mb Compile.cPlat bt lf) linux oracle i := by
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := Compile.cPlat) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk hsel.base
  have hE := selOps_extP (k := k) (c := c) (mb := mb) (bt := bt) (lf := lf) (lvo := lf.live P)
    (ms := Sel.fnSym P.main) (Ps := P) hk (platOk_linuxC true)
  -- every move is into an argument register, from an operand's place
  have hmsOk : ∀ p ∈ cMoves k c os, (selOps k c mb Compile.cPlat).EmitOk (k + c) fn.frame p := by
    intro p hp
    simp only [cMoves, List.mem_map] at hp
    obtain ⟨⟨r, o⟩, hro, rfl⟩ := hp
    have hr := List.of_mem_zip hro
    refine ⟨⟨r, rfl, ?_⟩, Sel.Ops.emitOk_place (O := selOps k c mb Compile.cPlat) (hos o hr.2)⟩
    have h1 := hr.1
    simp only [cArgRegs, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact free_of
  obtain ⟨hl, t₁, h1, h2, h3, h4, -, h5⟩ := hE.run_seq hO hM hok (tmp := .r10) free_of hms hmsOk
    (cMoves_nodup k c os) (cMoves_ne_r10 k c os) (t := m) rfl rfl hM.halted trivial
  refine ⟨t₁, by rw [← emit_eq (mb := mb) (pl := Compile.cPlat)]; exact h1, h2, h3, h4, fun i hi => ?_,
    fun r hr hr10 => ?_, by rw [← emit_eq (mb := mb) (pl := Compile.cPlat)]; exact hE.straight_emit hO oracle ms hl⟩
  · exact ((h5 (argReg i) (argReg_ne_r10 i)).trans (par_cMoves_arg k c os _ hi h6)).trans
      (hO.view_place hM (hos _ (List.getElem_mem hi)) (fun _ _ _ => rfl))
  · exact (h5 r hr10).trans (par_cMoves_other k c os _ hr)

/-- The Lin state after a C call at `s` with destination `d` and outcome `o`: the result word in
location `d`, the memory and the world of the outcome, at the next position. -/
def cAfter (s : Lin.State) (d : Nat) (o : Outcome) : Lin.State :=
  { s with pc := s.pc + 1, frame := s.frame.set d (o.rets.headD 0), mem := o.bytes, world := o.world }

/-- The simulation case of a call of a C function on x64 under the standard convention, for a
program `P` selected on the platform `cPlat` with live sets `lf` and any bottom activation `bt`.
The C function `x` sits at `ag`, where its code meets its signature with a conforming meaning
`F`. From a machine state related to a Lin state at a call of `x` whose argument kinds are
`x`'s, with `rsp` a multiple of 16, with the output buffers inside the data region and with the
stack of the call, its return address included, within `bound`, the following holds. The machine
runs at least one instruction and at most the call's instruction count plus `x`'s declared cost,
to a state related up to destroyed locations to `cAfter s d o`, where `o` is the meaning's outcome
for the machine's region base at the call and its memory at the callee's entry, which is the memory
at the call with the return address pushed, or to a halted state with `o`'s world when
`o`'s world has halted. Every machine state of the run has its stack pointer within `bound` below
the stack top. -/
def CCallSim.Statement : Prop :=
  ∀ (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (AP : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (bt : Sel.Bottom)
    (lf : RegAlloc.LiveFn) (bound : Nat),
    mb.abi = true → Millipede.X64.KC k c → Stable Ctx →
    Millipede.X64.SelectedWith k c mb lf P AP Compile.cPlat → P.Wf → bound ≤ 8 * N →
    let C := Millipede.X64.conv k c mb Compile.cPlat bt lf
    let D := C.base symTab
    ∀ (oracle : Oracle) (s : Lin.State) (m : MState Regs) (t : Nat) (fn : Lin.Fn)
      (f : Asm.Fn Millipede.X64.arch) (a : UInt64) (j : Nat) (x : CFn) (d : Nat)
      (args : List Flat.ExtArg) (n : Nat) (F : Meaning) (ag : UInt64),
      Ctx m.mem → Sel.MatchAt C P AP symTab lo N s m fn f a j → (m.regs.gpr .rsp).toNat % 16 = 0 →
      fn.code[s.pc]? = some (.ext x.sym x.noreturn d args (some n)) → cKinds args = some x.kinds →
      symTab x.sym = some ag → Spec Ctx x.sig ag F → x.Conform F →
      let vs := (cOps args).map (Flat.Operand.eval s.frame)
      (∀ r ∈ cOutRanges x.kinds vs, ∀ y, Memory.InRange r.1 r.2 y → Lin.inDataN D P.mem y 1 = true) →
      s.depth C.frameModel P + 8 * ((x.stack - 1) / 8 + 1) ≤ bound →
      ∃ h₀ : Flat.Heap, (∀ y, ¬ Memory.InRange (m.regs.gpr .rsp - 8) 8 y → h₀ y = m.mem.bytes y) ∧
      let o := F oracle (m.regs.gpr .r15) vs h₀ s.world
      ∃ n' m', (Sel.M (A := Millipede.X64.arch) Millipede.X64.linux).run oracle (m, t) n' =
          some (m', t + n') ∧ 0 < n' ∧
        n' ≤ (Millipede.X64.counts k c mb (lf.live P) Compile.cPlat).ins P s.fn s.pc fn
            (.ext x.sym x.noreturn d args (some n)) + x.costOf vs h₀ ∧
        ((o.world.halted = false ∧ ∃ s'', (C.flex P).R (cAfter s d o) s'' ∧
            ∃ fn' f' a' j', Sel.MatchAt C P AP symTab lo N s'' m' fn' f' a' j') ∨
          (o.world.halted = true ∧ m'.world = o.world)) ∧
        Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
          (fun y : MState Regs => (Sel.wa lo N - y.regs.gpr .rsp).toNat ≤ bound) (m, t) n'

open Millipede.X64 in
/-- A C call destroys every caller-saved location. -/
theorem kill_cCall {k c : Nat} {mb : Sel.Flags} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}
    {sym : String} {nr : Bool} {d n z : Nat} {args : List Flat.ExtArg} (h1 : k ≤ z) (h2 : z < k + c) :
    (conv k c mb Compile.cPlat bt lf).kill (.ext sym nr d args (some n)) z = true := by
  first
    | simp [conv, RegAlloc.Alloc.Classes.across, cls]; omega

/-- A preserved register is no argument register and not `r10`. -/
theorem preg_not_cArg {y : Nat} (hy : y < 6) :
    Millipede.X64.preg y ∉ Millipede.X64.cArgRegs ∧ Millipede.X64.preg y ≠ .r10 := by
  match y, hy with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide

open Millipede.X64 in
/-- `CCallSim.Statement` holds: the block of a C call and the callee run as the Lin step answered by the callee's meaning. The proof runs the moves, the call and the callee as one segment, and lets `Sel.Ops.sim_set` store the result and rebuild the relation. -/
theorem ccallSim : CCallSim.Statement := by
  intro k c mb P AP symTab lo N Ctx bt lf bound ha hk hCtx hsel hwf hbN C D oracle s m t fn f a j x d
    args n F ag hc hM hal16 hi hkind hag hspec hconf vs hout hdep
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := Compile.cPlat) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk hsel.base
  -- the block: the moves, the call and the store of `rax`
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨dd, hsi, -⟩ := hC.instr
  have hsi' : selInstr k c mb (lf.live P) P s.fn s.pc fn (.ext x.sym x.noreturn d args (some n))
      Compile.cPlat = .ok (b, dd) := hsi
  obtain ⟨-, -, hcb⟩ := selInstr_cCall hsi'
  obtain ⟨h6, -, ms, hms, hb, -⟩ := cCallBlock_inv hkind hcb
  have hcnt := counts_cCall hkind hsi'
  obtain ⟨hdx, hwo, hwm, hwq⟩ := hC.wf
  have hok := hC.sel.ok
  obtain ⟨t₁, hrun1, hmem1, hw1, hsp1, hargv1, hother1, hstr1⟩ :=
    run_cMoves (oracle := oracle) hk hsel hM hok (cOps_below hwo hwm hwq) h6 hms
  -- the moves as a segment
  let W := 8 * ((x.stack - 1) / 8 + 1)
  let X₁ := ops (ms.flatMap (emit k c))
  have hcode := hC.code
  rw [hb] at hcode
  obtain ⟨S1, hpc1⟩ := Sel.Ops.seg_pre (w := W) asmLaws laws hM hcode (hO.resolveAt_op _ _) hstr1 hrun1 t
  obtain ⟨-, hc₂⟩ := Sel.seqAt_append asmLaws hcode
  rw [show (SI.call (.sym x.sym) :: ops (stTo k c d .rax)) = [SI.call (.sym x.sym)] ++ ops (stTo k c d .rax)
    from rfl] at hc₂
  obtain ⟨hc₂, hc₃⟩ := Sel.seqAt_append asmLaws hc₂
  -- the stack
  have hdl := hM.depth_le
  have hroom := Sel.matchAt_room hM
  have htop := hM.region.top
  have hspm : m.regs.gpr .rsp = Sel.wa lo j := hM.sp
  have hj1 : 1 ≤ j := by omega
  have hj8 : x.stack ≤ 8 * j := by omega
  have hss : x.sig.stack = x.stack := rfl
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := wa_toNat (by omega)
  -- the call
  obtain ⟨t₂, hst2, hrip2, hsp2, hra2, hw2, hF2, -, hR2, hq2, hby2, hg2⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := t + (ms.flatMap (emit k c)).length) (lo := lo) (N := N)
      (i := j - 1) (hmem1 ▸ hc₂) hag hpc1
      (by rw [show j - 1 + 1 = j by omega]; exact hsp1.trans hspm) (by omega) (hmem1 ▸ hM.region)
      (by rw [hw1]; exact hM.halted)
  -- the data region
  obtain ⟨D', hD', hDlo, hDrel⟩ := hM.data
  have hDD : D = D' := by
    show C.base symTab = D'
    rw [Sel.Conv.base_of hD', conv_absData]; rfl
  subst hDD
  -- the callee's entry
  have hr15 : t₂.regs.gpr .r15 = m.regs.gpr .r15 := by
    rw [hg2 _ (by decide)]; exact hother1 _ (by decide) (by decide)
  have hbaseOf : x.sig.baseOf t₂.regs vs = m.regs.gpr .r15 := hr15
  have hw2' : t₂.world = s.world := by rw [hw2, hw1, hM.world]
  have hin : ∀ y, x.sig.Owned (m.regs.gpr .r15) vs y → Lin.inDataN D P.mem y 1 = true := by
    rintro y (hy | ⟨r, hr, hy⟩)
    · exact absurd hy (by simp [Memory.InRange, CFn.sig])
    · exact hout r hr y hy
  have hown : ∀ y, x.sig.Owned (m.regs.gpr .r15) vs y → y.toNat + 1 ≤ lo := fun y hy => by
    have := hin y hy
    simp [Lin.inDataN] at this; omega
  have hscr : ∀ y, x.sig.Scratch (t₂.regs.gpr .rsp) y →
      y.toNat = lo + (8 * (j - 1) - (x.sig.stack - 8)) +
        (y - (t₂.regs.gpr .rsp - UInt64.ofNat (x.sig.stack - 8))).toNat ∧
      (y - (t₂.regs.gpr .rsp - UInt64.ofNat (x.sig.stack - 8))).toNat < x.sig.stack - 8 := by
    intro y hy
    have hb : (t₂.regs.gpr .rsp - UInt64.ofNat (x.sig.stack - 8)).toNat =
        lo + (8 * (j - 1) - (x.sig.stack - 8)) := by
      rw [hsp2, UInt64.toNat_sub_of_le, hwaj1]
      · simp [CFn.sig]; omega
      · rw [UInt64.le_iff_toNat_le, hwaj1]; simp [CFn.sig]; omega
    exact ⟨by rw [toNat_inRange (by omega) hy, hb], hy⟩
  have hF02 : Memory.Frame m.mem t₂.mem := hmem1 ▸ hF2
  have hvs : vs.length = (cOps args).length := by simp [vs]
  have hpre : Pre x.sig ag vs t₂ :=
    { pc := hrip2
      align := by rw [hsp2, hwaj1]; rw [hspm, hwaj] at hal16; omega
      len := by rw [hvs, cOps_length args x.kinds hkind]; rfl
      argv := fun i h _ => by
        rw [hg2 _ (argReg_ne_rsp i), hargv1 i (by omega)]
        simp [vs]
      ret := ⟨_, by rw [hsp2]; exact Sel.readWord_wa hR2 (by omega)⟩
      retW := fun i hi => by
        rw [hsp2, Sel.wa_add, Nat.add_assoc]; exact (hR2.rw _ (by omega)).2
      top := by rw [hsp2, hwaj1]; simp only [CFn.sig]; omega
      low := fun r hr => by simp [CFn.sig] at hr
      rw := fun y hy => by
        rcases hy with hy | hy
        · rw [hbaseOf] at hy
          have := hin y hy
          simp only [Lin.inDataN, decide_eq_true_eq] at this
          obtain ⟨i, hi, rfl⟩ : ∃ i, i < P.mem ∧ y = D + UInt64.ofNat i :=
            ⟨y.toNat - D.toNat, by omega, by
              apply UInt64.toNat_inj.1
              simp [UInt64.toNat_add]; omega⟩
          have h1 := hDrel i hi
          refine ⟨?_, by rw [Sel.writable_frame hF02]; exact h1.2.1⟩
          have := h1.1
          simp only [Memory.readable, Memory.permAt, Memory.page] at this ⊢
          rw [hF02.1, hF02.2.1]; exact this
        · obtain ⟨h1, h2⟩ := hscr y hy
          rw [eq_ofNat (a := y) (x := lo + ((8 * (j - 1) - (x.sig.stack - 8)) + (y - (t₂.regs.gpr .rsp -
            UInt64.ofNat (x.sig.stack - 8))).toNat)) (by omega)]
          exact hR2.rw _ (by simp only [CFn.sig] at h2 ⊢; omega)
      apart := fun y hy ho => by
        rw [hbaseOf] at ho
        have := hown y ho; have := (hscr y hy).1; omega
      retApart := fun i hi => by
        rw [hbaseOf]
        have hy : (t₂.regs.gpr .rsp + UInt64.ofNat i).toNat = lo + 8 * (j - 1) + i := by
          rw [hsp2, Sel.wa_add]; simp; omega
        refine ⟨fun ho => by have := hown _ ho; omega, fun hs => ?_⟩
        have := hscr _ hs; omega
      running := by rw [hw2, hw1]; exact hM.halted }
  -- the callee's run
  obtain ⟨n₃, t₃, c₃, hrun3, hcost3, hstk3, hpost3⟩ := hspec oracle vs t₂ (hCtx _ _ hF02 hc) hpre trivial
  rw [hbaseOf, hw2'] at hcost3 hpost3
  have hcost' : c₃ ≤ x.costOf vs t₂.mem.bytes := hcost3
  obtain ⟨-, hc3n, hrun3'⟩ := run_trim (oracle := oracle) n₃ (t₂, 0) (t₃, c₃) hrun3
  simp only [Nat.sub_zero] at hrun3'
  have hsp28 : t₂.regs.gpr .rsp + 8 = m.regs.gpr .rsp := by
    rw [hsp2, hspm]; apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, hwaj1, hwaj]; simp; omega
  have hwm8 : Sel.wa lo (j - 1) = m.regs.gpr .rsp - 8 := by
    rw [← hsp28, ← hsp2]; simp
  refine ⟨t₂.mem.bytes, fun y hy => by rw [hby2 y (by rwa [hwm8]), hmem1], ?_⟩
  intro o
  -- the legs of the run, within `W` bytes below `rsp` at the call
  have hQ : ∀ y : MState Regs, (t₂.regs.gpr .rsp + 8 - y.regs.gpr .rsp).toNat ≤ x.stack →
      Sel.SpWin (A := arch) W m y := fun y hy => by
    show (m.regs.gpr .rsp - y.regs.gpr .rsp).toNat ≤ W
    rw [← hsp28]; omega
  have hsp1m : t₁.regs.gpr .rsp = m.regs.gpr .rsp := hsp1
  have L2 : Sel.Leg (A := arch) linux oracle (Sel.SpWin (A := arch) W m) t₁ (t + (ms.flatMap (emit k c)).length) 1 t₂ :=
    Sel.Leg.one hst2 (by show (m.regs.gpr .rsp - t₁.regs.gpr .rsp).toNat ≤ W; rw [hsp1m]; simp)
      (by show (m.regs.gpr .rsp - t₂.regs.gpr .rsp).toNat ≤ W
          rw [← hsp28, show t₂.regs.gpr .rsp + 8 - t₂.regs.gpr .rsp = 8 by grind]; show 8 ≤ W; omega)
  have L3 : Sel.Leg (A := arch) linux oracle (Sel.SpWin (A := arch) W m) t₂ (t + (ms.flatMap (emit k c)).length + 1)
      c₃ t₃ := by
    have h := run_clock (oracle := oracle) (t + (ms.flatMap (emit k c)).length + 1) c₃ (t₂, 0) (t₃, c₃) hrun3'
    simp only [Nat.zero_add] at h
    refine ⟨by rw [h, Nat.add_comm c₃], fun i hi y hy => ?_⟩
    obtain ⟨z, hz, hb'⟩ := hstk3 i (by omega)
    have h' := run_clock (oracle := oracle) (t + (ms.flatMap (emit k c)).length + 1) i (t₂, 0) z hz
    simp only [Nat.zero_add] at h'
    have : y = (z.1, z.2 + (t + (ms.flatMap (emit k c)).length + 1)) := by
      have := hy.symm.trans h'; cases this; rfl
    subst this
    exact hQ z.1 hb'
  have L23 := L2.trans L3
  have L := S1.leg.trans L23
  -- the stack bound
  have hwaN : (Sel.wa lo N - Sel.wa lo j).toNat = 8 * (N - j) := by
    rw [UInt64.toNat_sub_of_le, hwaj, wa_toNat (by omega)]
    · omega
    · rw [UInt64.le_iff_toNat_le, hwaj, wa_toNat (by omega)]; omega
  have hB : ∀ y : MState Regs, Sel.SpWin (A := arch) W m y → (Sel.wa lo N - y.regs.gpr .rsp).toNat ≤ bound :=
    fun y hy => by
      have h1 : (m.regs.gpr .rsp - y.regs.gpr .rsp).toNat ≤ W := hy
      have := toNat_sub_le (Sel.wa lo N) (m.regs.gpr .rsp) (y.regs.gpr .rsp)
      rw [hspm] at this h1; omega
  have hblen : b.length = (ms.flatMap (emit k c)).length + 1 + (stTo k c d .rax).length := by
    rw [hb]; simp [ops]; omega
  split at hpost3
  · -- the callee halted
    refine ⟨_, t₃, L.run, by omega, ?_, Or.inr ⟨‹_›, hpost3⟩, L.all.mono hB⟩
    rw [hcnt, hblen]
    refine Nat.le_trans ?_ (Nat.add_le_add_left hcost' _)
    exact (fun u v : Nat => (by omega : u + (1 + c₃) ≤ u + 1 + v + c₃)) _ _
  · rename_i hh
    have hP := hpost3
    have hh' : o.world.halted = false := by simpa using hh
    -- the callee's return
    have hR3 : Sel.Region t₃.mem lo N := Sel.region_frame hR2 hP.frame
    have hF13 : Memory.Frame m.mem t₃.mem := hF02.trans hP.frame
    have hrip3 : t₃.regs.rip = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize arch X₁) +
        UInt64.ofNat (Asm.seqSize arch [SI.call (.sym x.sym)]) := by
      have h1 := hP.pc
      rw [hsp2, Sel.readWord_wa hR2 (by omega), hra2] at h1
      exact (Option.some.inj h1).symm
    -- the words from the running frame up are those before the call
    have hwords : ∀ q, j ≤ q → q < N → Sel.word t₃.mem lo q = Sel.word m.mem lo q := by
      intro q h1 h2
      refine (word_congr fun i hi => ?_).trans (by rw [hq2 q h2 (by omega), hmem1])
      have hy : (Sel.wa lo q + UInt64.ofNat i).toNat = lo + 8 * q + i := by
        rw [Sel.wa_add]; simp; omega
      exact hP.other _ (by rw [hbaseOf]; exact fun ho => by have := hown _ ho; omega)
        (fun hs => by have := hscr _ hs; omega)
    -- the preserved registers
    have hpregs : ∀ y, y < 6 → t₃.regs.gpr (preg y) = t₁.regs.gpr (preg y) := fun y hy => by
      rw [hP.saved _ (preg_mem_saved hy), hg2 _ (preg_ne_rsp y)]
    have hK : ∀ z, z < k + c → z ≠ d →
        (z < k ∨ (conv k c mb Compile.cPlat bt lf).kill (.ext x.sym x.noreturn d args (some n)) z = false) →
        t₃.regs.gpr (loc k z) = m.regs.gpr (loc k z) := by
      intro z hz _ hzk
      have hzk' : z < k := by
        rcases hzk with h | h
        · exact h
        · exact Nat.lt_of_not_le fun h' => by rw [kill_cCall h' hz] at h; cases h
      have h6' : z < 6 := by have : k ≤ maxK := hk.1; simp only [maxK] at this; omega
      rw [loc_of_lt hzk', hpregs z h6']
      exact hother1 _ (preg_not_cArg h6').1 (preg_not_cArg h6').2
    -- the data region holds the meaning's bytes
    have hD3 : Sel.DataOk C P symTab lo t₃.mem o.bytes := by
      refine ⟨D, hD', hDlo, fun i hi => ?_⟩
      have h1 := hDrel i hi
      have hy : (D + UInt64.ofNat i).toNat = D.toNat + i := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp; omega
      refine ⟨?_, by rw [Sel.writable_frame hF13]; exact h1.2.1, ?_⟩
      · have := h1.1
        simp only [Memory.readable, Memory.permAt, Memory.page] at this ⊢
        rw [hF13.1, hF13.2.1]; exact this
      · show t₃.mem.bytes (D + UInt64.ofNat i) = o.bytes (D + UInt64.ofNat i)
        by_cases ho : x.sig.Owned (m.regs.gpr .r15) vs (D + UInt64.ofNat i)
        · exact hP.owned _ (by rw [hbaseOf]; exact ho)
        · rw [hP.other _ (by rw [hbaseOf]; exact ho) (fun hs => by have := (hscr _ hs).1; omega)]
          exact (hconf.keeps oracle _ vs _ _ _ ho).symm
    -- the result word
    have hlen := hconf.one oracle (m.regs.gpr .r15) vs t₂.mem.bytes s.world
    obtain ⟨r0, hr0⟩ := List.length_eq_one_iff.1 hlen
    have hv : t₃.regs.gpr .rax = o.rets.headD 0 := by
      have := hP.rets 0 (by omega)
      show _ = (F oracle (m.regs.gpr .r15) vs t₂.mem.bytes s.world).rets.headD 0
      simp only [hr0] at this ⊢
      exact this
    -- the call and the callee as one segment
    have Seg2 : Sel.Seg (A := arch) linux oracle C symTab W t₁ (t + (ms.flatMap (emit k c)).length)
        (1 + c₃) t₃ :=
      ⟨L23.mono fun _ h => Sel.spWin_congr hsp1m.symm h, by show t₃.regs.gpr .rsp = t₁.regs.gpr .rsp; rw [hP.sp, hsp28, hsp1m],
        hF2.trans hP.frame, fun h => KeepsCaller.of_eq (fun y _ hy => hpregs y hy) h, rfl⟩
    obtain ⟨m', hrun', hR', hall'⟩ := Sel.Ops.sim_set hO asmLaws laws hM hok hC.blk hi hdx
      (fun y h => by simpa [RegAlloc.Live.defs] using h) hsel.clobOk
      (hO.saves_of hM hi (by simp [RegAlloc.Live.defs]) hdx (by simp))
      (X := X₁ ++ [SI.call (.sym x.sym)]) (post := stTo k c d .rax) (Or.inl ⟨rfl, trivial⟩)
      (by rw [hb]; simp only [X₁, ops, List.append_assoc]; rfl) hC.code (S1.trans Seg2)
      (by show t₃.regs.rip = _
          rw [hrip3, Asm.seqSize_append]
          simp only [UInt64.ofNat_add, UInt64.add_assoc])
      hR3 (fun i h1 h2 _ => hwords i h1 h2) hK hD3 trivial hP.world hh' hv
    obtain ⟨s'', h1, h2⟩ := hR'
    refine ⟨_, m', hrun', by omega, ?_, Or.inl ⟨hh', s'', h1, fn, f, a, j, h2⟩, hall'.mono hB⟩
    rw [hcnt, hblen]
    refine Nat.le_trans ?_ (Nat.add_le_add_left hcost' _)
    exact (fun u v : Nat => (by omega : u + (1 + c₃) + v ≤ u + 1 + v + c₃)) _ _

end Millipede.Comp.X64
