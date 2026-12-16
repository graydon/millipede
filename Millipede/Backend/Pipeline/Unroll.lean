module

import Millipede.Backend.Pipeline.Pad
public import Millipede.Backend.Pipeline.UnrollStep

/-!
# Loop unrolling: simulation and pass interface

`unrollCode` unrolls small loops with constant bounds in a Lin function after constant folding,
and `checkUnroll` validates the rewritten code one loop at a time.

This module proves the whole-loop simulation invariant `Rel` and derives `checkUnroll_sound`,
showing that every accepted rewriting keeps what `fn` returns (`Opt.Keeps`) together with its exact
charged `tick` cost. `pass` exposes the validated optimiser pass with its growth cap.
-/

@[expose] public section

namespace Millipede.Backend.Unroll

open Millipede.Lin

/-! ## Loop simulation -/

section LoopSim

variable (width : Nat) (setting : Setting Nat width) (pre : List (Instr Nat))
  (lp : Loop) (post unrolled : List (Instr Nat))

private inductive Rel (width : Nat) (pre : List (Instr Nat)) (lp : Loop)
    (post unrolled : List (Instr Nat)) : State Nat width → State Nat width → Prop where
  | pre (oldSt newSt : State Nat width) :
      oldSt.pc < pre.length → newSt.pc = oldSt.pc →
      Agree width (scratch lp) oldSt newSt → Rel width pre lp post unrolled oldSt newSt
  | post (oldSt newSt : State Nat width) (d : Nat) :
      oldSt.pc = pre.length + lp.toInstrs.length + d →
      newSt.pc = pre.length + unrolled.length + d →
      Agree width (scratch lp) oldSt newSt → Rel width pre lp post unrolled oldSt newSt
  | enter (oldSt newSt : State Nat width) :
      oldSt.pc = pre.length → newSt.pc = pre.length →
      Agree width (scratch lp) oldSt newSt → Rel width pre lp post unrolled oldSt newSt
  | iter (oldSt newSt : State Nat width) (k : Nat)
      (before body rest : List (Instr Nat)) (f : Nat → Nat) (innerPc : Nat) :
      k < lp.hi - lp.lo → unrolled = before ++ body ++ rest →
      UnrollBody lp k f body → UnrollTail lp (k + 1) (lp.hi - lp.lo) rest →
      innerPc ≤ lp.body.length →
      oldSt.pc = pre.length + lp.initInstrs.length + lp.guardInstrs.length + innerPc →
      newSt.pc = pre.length + before.length + 1 + innerPc →
      Agree width (guardRegs lp) oldSt newSt →
      oldSt.vals lp.counter = BitVec.ofNat width (lp.lo + k) →
      (∀ b, lp.bound = some b → oldSt.vals b = BitVec.ofNat width lp.hi) →
      Rel width pre lp post unrolled oldSt newSt

private theorem outer_jump_target
    (hFresh : ∀ l' ∈ labelsOf unrolled,
      l' ∉ labelsOf (pre ++ lp.toInstrs ++ post) ∧ l' ∉ jumpTargets (pre ++ lp.toInstrs ++ post))
    {t opc : Nat} (ht : t ∉ loopLabels lp ∧ t ∉ labelsOf lp.body)
    (hfind : findLabel (pre ++ lp.toInstrs ++ post) t = some opc) :
    (t ∈ labelsOf pre ∧ findLabel (pre ++ unrolled ++ post) t = some opc ∧ opc < pre.length) ∨
    (∃ d, opc = pre.length + lp.toInstrs.length + d ∧
      findLabel (pre ++ unrolled ++ post) t = some (pre.length + unrolled.length + d)) := by
  have hmem := (findLabel_mem_labelsOf hfind).1
  by_cases hpre : t ∈ labelsOf pre
  · rw [List.append_assoc, findLabel_append_mem hpre] at hfind
    exact .inl ⟨hpre, by rw [List.append_assoc, findLabel_append_mem hpre, hfind],
      (findLabel_mem_labelsOf hfind).2⟩
  · have hnotin1 : t ∉ labelsOf (pre ++ lp.toInstrs) := by
      rw [labelsOf_append, labelsOf_toInstrs, List.mem_append, List.mem_append]
      rintro (h | h | h)
      · exact hpre h
      · exact ht.1 h
      · exact ht.2 h
    rw [findLabel_append_notin hnotin1] at hfind
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hfind
    have hnotin2 : t ∉ labelsOf (pre ++ unrolled) := by
      rw [labelsOf_append, List.mem_append]
      rintro (h | hm)
      · exact hpre h
      · exact (hFresh t hm).1 hmem
    refine .inr ⟨d, by simp [List.length_append], ?_⟩
    rw [findLabel_append_notin hnotin2, hd]; simp [List.length_append]

private theorem scratch_sub (lp : Loop) : ∀ x ∈ guardRegs lp, x ∈ scratch lp :=
  fun _ hx => List.mem_cons_of_mem _ hx

private theorem agree_after_mov_counter {width : Nat} {lp : Loop}
    {st1 st2 newSt : State Nat width} {n : Nat}
    (hs1 : Agree width (scratch lp) st1 newSt)
    (hs2 : Agree width (guardRegs lp) st1 st2)
    (hcnt : st2.vals lp.counter = BitVec.ofNat width n) :
    Agree width (guardRegs lp) st2
      { newSt with pc := newSt.pc + 1, vals := setVal newSt.vals lp.counter (BitVec.ofNat width n) } := by
  refine ⟨fun x hx => ?_, hs2.mem.symm.trans hs1.mem, hs2.world.symm.trans hs1.world,
    hs2.cost.symm.trans hs1.cost, hs2.calls.symm.trans hs1.calls⟩
  by_cases hxc : x = lp.counter
  · subst hxc; simp [hcnt, setVal]
  · have hxsc : x ∉ scratch lp := fun hs => by
      simp only [scratch, List.mem_cons] at hs; rcases hs with rfl | hg <;> contradiction
    simp [setVal, hxc, ← hs2.vals x hx, hs1.vals x hxsc]

private theorem step_outer
    (hSafe : LoopSafe width pre lp post)
    (hFresh : ∀ l' ∈ labelsOf unrolled,
      l' ∉ labelsOf (pre ++ lp.toInstrs ++ post) ∧ l' ∉ jumpTargets (pre ++ lp.toInstrs ++ post))
    {oi : Instr Nat} {oldSt newSt : State Nat width} {fuel : Nat} {out : Returned width}
    (hoi : oi ∈ pre ++ post)
    (hold : (pre ++ lp.toInstrs ++ post)[oldSt.pc]? = some oi)
    (hnew : (pre ++ unrolled ++ post)[newSt.pc]? = some oi)
    (ha : Agree width (scratch lp) oldSt newSt)
    (hrun : runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running oldSt) =
      some (.returned out))
    (ih : ∀ f', f' < fuel → ∀ a b, Rel width pre lp post unrolled a b →
      runSteps setting (pre ++ lp.toInstrs ++ post) f' (.running a) = some (.returned out) →
      ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running b) = some (.returned out))
    (hNext : ∀ a b, a.pc = oldSt.pc + 1 → b.pc = newSt.pc + 1 →
      Agree width (scratch lp) a b → Rel width pre lp post unrolled a b) :
    ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running newSt) = some (.returned out) := by
  cases fuel with
  | zero => simp [runSteps] at hrun
  | succ f =>
    simp only [runSteps] at hrun
    cases hstep : step setting (pre ++ lp.toInstrs ++ post) oldSt with
    | none => rw [hstep] at hrun; cases hrun
    | some cfg =>
      rw [hstep] at hrun
      have hnew' : (pre ++ unrolled ++ post)[newSt.pc]? = some (renameInstrLabels id oi) := by
        cases oi <;> exact hnew
      have hls := step_lockstep hold hnew' hstep (hSafe.outerUses oi hoi) ha
      cases cfg with
      | returned out' =>
        have hout : out' = out := by
          cases f <;> simp only [runSteps, Option.some.injEq, Config.returned.injEq] at hrun <;> exact hrun
        subst hout
        exact ⟨1, by rw [runSteps, hls.1 out' rfl]; rfl⟩
      | running oldSt' =>
        rcases hls.2 oldSt' rfl with ⟨hpc1, newSt', hsn, hpc2, ha'⟩ | ⟨t, ht, hfind, ha', hjump⟩
        · exact runSteps_cons hsn (ih f (Nat.lt_succ_self f) oldSt' newSt' (hNext _ _ hpc1 hpc2 ha') hrun)
        · rcases outer_jump_target pre lp post unrolled hFresh (hSafe.outerJumps oi hoi t ht) hfind with
            ⟨_, hfn, hlt⟩ | ⟨d, hpc1, hfn⟩
          · exact runSteps_cons (hjump _ hfn)
              (ih f (Nat.lt_succ_self f) oldSt' _
                (Rel.pre oldSt' _ hlt rfl ⟨ha'.vals, ha'.mem, ha'.world, ha'.cost, ha'.calls⟩) hrun)
          · exact runSteps_cons (hjump _ hfn)
              (ih f (Nat.lt_succ_self f) oldSt' _
                (Rel.post oldSt' _ d hpc1 rfl ⟨ha'.vals, ha'.mem, ha'.world, ha'.cost, ha'.calls⟩) hrun)

private theorem rel_sim_head
    (hNodupOld : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hSafe : LoopSafe width pre lp post)
    (hPost : ∃ tail, post = .label lp.lExit :: tail)
    {fuel f1 k : Nat} {st1 newSt : State Nat width} {out : Returned width}
    (before rest : List (Instr Nat))
    (hunr : unrolled = before ++ rest)
    (hTail : UnrollTail lp k (lp.hi - lp.lo) rest)
    (hpc1 : st1.pc = pre.length + lp.initInstrs.length)
    (hpc2 : newSt.pc = pre.length + before.length)
    (ha1 : Agree width (scratch lp) st1 newSt)
    (hn : lp.lo + k < 2 ^ width)
    (hc1 : st1.vals lp.counter = BitVec.ofNat width (lp.lo + k))
    (hb1 : ∀ b, lp.bound = some b → st1.vals b = BitVec.ofNat width lp.hi)
    (hlt1 : f1 < fuel)
    (hr1 : runSteps setting (pre ++ lp.toInstrs ++ post) f1 (.running st1) =
      some (.returned out))
    (ih : ∀ f', f' < fuel → ∀ a b, Rel width pre lp post unrolled a b →
      runSteps setting (pre ++ lp.toInstrs ++ post) f' (.running a) = some (.returned out) →
      ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running b) = some (.returned out)) :
    ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running newSt) = some (.returned out) := by
  by_cases hk : k < lp.hi - lp.lo
  · cases hTail with
    | done _ _ h => exact False.elim (Nat.not_le_of_gt hk h)
    | more _hlt hBody hRest =>
      rename_i f' body' rest'
      obtain ⟨f2, st2, hlt2, hr2, hpc2', ha2, hc2, hb2⟩ :=
        (runGuard_exec width setting pre lp post hNodupOld hSafe hPost hpc1 hn hc1 hb1 hr1).1 (by omega)
      have hmov : (pre ++ unrolled ++ post)[newSt.pc]? =
          some (.mov lp.counter (.imm (lp.lo + k))) := by
        have hmid := getElem?_mid (pre ++ before) (body' ++ rest') post (i := 0) (by rw [hBody.1]; simp)
        rw [show pre ++ unrolled ++ post = (pre ++ before) ++ (body' ++ rest') ++ post by
          rw [hunr]; simp [List.append_assoc]]
        rw [hpc2, show pre.length + before.length = (pre ++ before).length + 0 by simp, hmid,
          List.getElem?_append_left (by rw [hBody.1]; simp), hBody.1]
        rfl
      have hsn := Backend.step_mov setting hmov
      dsimp only [State.next, Operand.eval] at hsn
      exact runSteps_cons hsn (ih f2 (by omega) st2 _
        (Rel.iter st2 _ k before body' rest' f' 0 hk (by rw [hunr, List.append_assoc]) hBody hRest
          (Nat.zero_le _) hpc2' (by simp [hpc2]) (agree_after_mov_counter ha1 ha2 hc2) hc2 hb2) hr2)
  · cases hTail with
    | done =>
      obtain ⟨f2, st2, hlt2, hr2, hpc2', ha2⟩ :=
        (runGuard_exec width setting pre lp post hNodupOld hSafe hPost hpc1 hn hc1 hb1 hr1).2 (by omega)
      exact ih f2 (by omega) st2 newSt
        (Rel.post st2 newSt 0 hpc2' (by rw [hunr]; simp [hpc2]) (agree_trans (agree_symm ha2) ha1)) hr2
    | more h => exact False.elim (hk h)

private theorem rel_sim_iter_jump
    (hNodupOld : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hNodupU : (labelsOf unrolled).Nodup)
    (hSafe : LoopSafe width pre lp post)
    (hFresh : ∀ l' ∈ labelsOf unrolled,
      l' ∉ labelsOf (pre ++ lp.toInstrs ++ post) ∧ l' ∉ jumpTargets (pre ++ lp.toInstrs ++ post))
    {k : Nat} {before body rest : List (Instr Nat)} {f : Nat → Nat}
    (hk : k < lp.hi - lp.lo) (hunr : unrolled = before ++ body ++ rest)
    (hBody : UnrollBody lp k f body) (hRest : UnrollTail lp (k + 1) (lp.hi - lp.lo) rest)
    {oi : Instr Nat} (hoimem : oi ∈ lp.body)
    {oldSt' newSt : State Nat width} {f0 : Nat} {out : Returned width}
    {t : Nat} (ht : t ∈ jumpTargetsInstr oi)
    (hfind : findLabel (pre ++ lp.toInstrs ++ post) t = some oldSt'.pc)
    (ha' : Agree width (guardRegs lp) oldSt' newSt)
    (hc' : oldSt'.vals lp.counter = BitVec.ofNat width (lp.lo + k))
    (hb' : ∀ b, lp.bound = some b → oldSt'.vals b = BitVec.ofNat width lp.hi)
    (hjump : ∀ npc, findLabel (pre ++ unrolled ++ post) (f t) = some npc →
      step setting (pre ++ unrolled ++ post) newSt = some (.running { newSt with pc := npc }))
    (hrun : runSteps setting (pre ++ lp.toInstrs ++ post) f0 (.running oldSt') =
      some (.returned out))
    (ih : ∀ a b, Rel width pre lp post unrolled a b →
      runSteps setting (pre ++ lp.toInstrs ++ post) f0 (.running a) = some (.returned out) →
      ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running b) = some (.returned out)) :
    ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running newSt) = some (.returned out) := by
  by_cases htmem : t ∈ labelsOf lp.body
  · have hnotpfx : t ∉ labelsOf (pre ++ lp.initInstrs ++ lp.guardInstrs) := by
      have hsub : labelsOf (pre ++ lp.toInstrs ++ post) =
          labelsOf (pre ++ lp.initInstrs ++ lp.guardInstrs) ++
            labelsOf lp.body ++ labelsOf (lp.stepInstrs ++ post) := by
        simp [Loop.toInstrs, labelsOf_append, List.append_assoc]
      have hnd := hNodupOld; rw [hsub, List.nodup_append] at hnd
      intro hm; exact (List.nodup_append.mp hnd.1).2.2 _ hm _ htmem rfl
    have hfold := hfind
    rw [show pre ++ lp.toInstrs ++ post =
        (pre ++ lp.initInstrs ++ lp.guardInstrs) ++ (lp.body ++ (lp.stepInstrs ++ post)) by
          simp [Loop.toInstrs, List.append_assoc],
      findLabel_append_notin hnotpfx, findLabel_append_mem htmem] at hfold
    obtain ⟨tPc, htPc, hpcOld⟩ := Option.map_eq_some_iff.mp hfold
    have htlt := (findLabel_mem_labelsOf htPc).2
    have hftmem : f t ∈ labelsOf body := by
      rw [hBody.1, labelsOf_cons]; simp [Backend.labelOf, labelsOf_map_rename]
      exact ⟨t, htmem, rfl⟩
    have hfpre : f t ∉ labelsOf pre := fun hm =>
      (hFresh (f t) (by rw [hunr]; simp [labelsOf_append, hftmem])).1 (by simp [labelsOf_append, hm])
    have hfbef : f t ∉ labelsOf before := by
      have hu := hNodupU; rw [hunr, labelsOf_append, labelsOf_append, List.nodup_append] at hu
      intro hm; exact (List.nodup_append.mp hu.1).2.2 _ hm _ hftmem rfl
    have hfnot : f t ∉ labelsOf (pre ++ before) := by
      rw [labelsOf_append, List.mem_append]; intro h; rcases h with h | h <;> contradiction
    have hfnew : findLabel (pre ++ unrolled ++ post) (f t) =
        some (pre.length + before.length + 1 + tPc) := by
      rw [show pre ++ unrolled ++ post = (pre ++ before) ++ (body ++ (rest ++ post)) by
          rw [hunr]; simp [List.append_assoc],
        findLabel_append_notin hfnot, findLabel_append_mem (xs := body) hftmem,
        hBody.1, Backend.findLabel_cons]
      simp [Backend.labelOf, findLabel_rename_mem hBody.2.2 htmem, htPc,
        List.length_append, Nat.add_assoc, Nat.add_comm tPc 1]
    exact runSteps_cons (hjump _ hfnew) (ih oldSt' _
      (Rel.iter oldSt' _ k before body rest f tPc hk hunr hBody hRest (by omega)
        (by rw [← hpcOld]; simp [List.length_append, Nat.add_assoc]) rfl
        ⟨ha'.vals, ha'.mem, ha'.world, ha'.cost, ha'.calls⟩ hc' hb') hrun)
  · have hft : f t = t := hBody.2.1 t htmem
    have ham := agree_mono (scratch_sub lp) ha'
    rcases outer_jump_target pre lp post unrolled hFresh ⟨hSafe.bodyJumps oi hoimem t ht, htmem⟩ hfind with
      ⟨_, hfn, hlt⟩ | ⟨d, hpc1', hfn⟩
    · rw [hft] at hjump
      exact runSteps_cons (hjump _ hfn) (ih oldSt' _
        (Rel.pre oldSt' _ hlt rfl ⟨ham.vals, ham.mem, ham.world, ham.cost, ham.calls⟩) hrun)
    · rw [hft] at hjump
      exact runSteps_cons (hjump _ hfn) (ih oldSt' _
        (Rel.post oldSt' _ d hpc1' rfl ⟨ham.vals, ham.mem, ham.world, ham.cost, ham.calls⟩) hrun)

private theorem rel_sim_iter_step
    (hNodupOld : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hNodupU : (labelsOf unrolled).Nodup)
    (hSafe : LoopSafe width pre lp post)
    (hFresh : ∀ l' ∈ labelsOf unrolled,
      l' ∉ labelsOf (pre ++ lp.toInstrs ++ post) ∧ l' ∉ jumpTargets (pre ++ lp.toInstrs ++ post))
    {fuel k innerPc : Nat} {oldSt newSt : State Nat width} {out : Returned width}
    {before body rest : List (Instr Nat)} {f : Nat → Nat}
    (hk : k < lp.hi - lp.lo) (hunr : unrolled = before ++ body ++ rest)
    (hBody : UnrollBody lp k f body) (hRest : UnrollTail lp (k + 1) (lp.hi - lp.lo) rest)
    (hlt : innerPc < lp.body.length)
    (hpc1 : oldSt.pc = pre.length + lp.initInstrs.length + lp.guardInstrs.length + innerPc)
    (hpc2 : newSt.pc = pre.length + before.length + 1 + innerPc)
    (ha : Agree width (guardRegs lp) oldSt newSt)
    (hc : oldSt.vals lp.counter = BitVec.ofNat width (lp.lo + k))
    (hb : ∀ b, lp.bound = some b → oldSt.vals b = BitVec.ofNat width lp.hi)
    (hrun : runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running oldSt) =
      some (.returned out))
    (ih : ∀ f', f' < fuel → ∀ a b, Rel width pre lp post unrolled a b →
      runSteps setting (pre ++ lp.toInstrs ++ post) f' (.running a) = some (.returned out) →
      ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running b) = some (.returned out)) :
    ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running newSt) = some (.returned out) := by
  cases fuel with
  | zero => simp [runSteps] at hrun
  | succ f0 =>
    simp only [runSteps] at hrun
    let oi := lp.body[innerPc]
    have hoimem : oi ∈ lp.body := List.getElem_mem hlt
    have hold : (pre ++ lp.toInstrs ++ post)[oldSt.pc]? = some oi := by
      have heq : pre ++ lp.toInstrs ++ post =
          (pre ++ lp.initInstrs ++ lp.guardInstrs) ++ lp.body ++ (lp.stepInstrs ++ post) := by
        simp [Loop.toInstrs, List.append_assoc]
      rw [heq, hpc1]
      have hmid := getElem?_mid (pre ++ lp.initInstrs ++ lp.guardInstrs) lp.body
        (lp.stepInstrs ++ post) hlt
      simpa [List.length_append, Nat.add_assoc, List.getElem?_eq_getElem hlt, oi] using hmid
    have hnew : (pre ++ unrolled ++ post)[newSt.pc]? = some (renameInstrLabels f oi) := by
      have heq : pre ++ unrolled ++ post = (pre ++ before) ++ body ++ (rest ++ post) := by
        rw [hunr]; simp [List.append_assoc]
      rw [heq, hpc2]
      have hmid := getElem?_mid (pre ++ before) body (rest ++ post) (i := 1 + innerPc)
        (by rw [hBody.1]; simp; omega)
      conv at hmid =>
        rhs; rw [hBody.1, show 1 + innerPc = innerPc + 1 by omega]
        simp [List.getElem?_map, List.getElem?_eq_getElem hlt, oi]
      simpa [List.length_append, Nat.add_assoc] using hmid
    cases hstep : step setting (pre ++ lp.toInstrs ++ post) oldSt with
    | none => rw [hstep] at hrun; cases hrun
    | some cfg =>
      rw [hstep] at hrun
      have hls := step_lockstep hold hnew hstep (hSafe.bodyUses oi hoimem) ha
      cases cfg with
      | returned out' =>
        have hout : out' = out := by
          cases f0 <;> simp only [runSteps, Option.some.injEq, Config.returned.injEq] at hrun <;> exact hrun
        subst hout; exact ⟨1, by rw [runSteps, hls.1 out' rfl]; rfl⟩
      | running oldSt' =>
        have hpres : ∀ x, x ∈ scratch lp → oldSt'.vals x = oldSt.vals x := fun x hx =>
          step_preserves_vals (hSafe.bodyNoCall oi hoimem) hold hstep
            fun r hr h => hSafe.bodyDefs oi hoimem r hr (h ▸ hx)
        have hc' := (hpres lp.counter (by simp [scratch])).trans hc
        have hb' : ∀ b, lp.bound = some b → oldSt'.vals b = BitVec.ofNat width lp.hi := fun b hbeq =>
          (hpres b (by simp [scratch, guardRegs, hbeq])).trans (hb b hbeq)
        rcases hls.2 oldSt' rfl with ⟨hpc1', newSt', hsn, hpc2', ha'⟩ | ⟨t, ht, hfind, ha', hjump⟩
        · exact runSteps_cons hsn (ih f0 (Nat.lt_succ_self f0) oldSt' newSt'
            (Rel.iter oldSt' newSt' k before body rest f (innerPc + 1) hk hunr hBody hRest
              (by omega) (by omega) (by omega) ha' hc' hb') hrun)
        · exact rel_sim_iter_jump width setting pre lp post unrolled hNodupOld hNodupU hSafe hFresh
            hk hunr hBody hRest hoimem ht hfind ha' hc' hb' hjump hrun (ih f0 (Nat.lt_succ_self f0))

private theorem rel_sim
    (hNodupOld : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hNodupU : (labelsOf unrolled).Nodup)
    (hSafe : LoopSafe width pre lp post)
    (hPost : ∃ tail, post = .label lp.lExit :: tail)
    (hFresh : ∀ l' ∈ labelsOf unrolled,
      l' ∉ labelsOf (pre ++ lp.toInstrs ++ post) ∧ l' ∉ jumpTargets (pre ++ lp.toInstrs ++ post))
    (hTail : UnrollTail lp 0 (lp.hi - lp.lo) unrolled)
    (fuel : Nat) : ∀ oldSt newSt out, Rel width pre lp post unrolled oldSt newSt →
      runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running oldSt) = some (.returned out) →
      ∃ nf, runSteps setting (pre ++ unrolled ++ post) nf (.running newSt) = some (.returned out) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro oldSt newSt out hrel hrun
    have ih' := fun f' hf' a b hr => ih f' hf' a b out hr
    cases hrel with
    | pre hlt hpc ha =>
      obtain ⟨oi, hoi⟩ : ∃ oi, pre[oldSt.pc]? = some oi := ⟨pre[oldSt.pc], List.getElem?_eq_getElem hlt⟩
      refine step_outer width setting pre lp post unrolled hSafe hFresh
        (List.mem_append_left post (List.mem_of_getElem? hoi))
        (by rw [List.append_assoc, List.getElem?_append_left hlt, hoi])
        (by rw [hpc, List.append_assoc, List.getElem?_append_left hlt, hoi]) ha hrun ih' fun a b _ _ ha' => ?_
      by_cases hlt' : a.pc < pre.length
      · exact Rel.pre a b hlt' (by omega) ha'
      · exact Rel.enter a b (by omega) (by omega) ha'
    | post d hpc1 hpc2 ha =>
      by_cases hd : d < post.length
      · obtain ⟨oi, hoi⟩ : ∃ oi, post[d]? = some oi := ⟨post[d], List.getElem?_eq_getElem hd⟩
        exact step_outer width setting pre lp post unrolled hSafe hFresh
          (List.mem_append_right pre (List.mem_of_getElem? hoi))
          (by rw [hpc1, List.getElem?_append_right (by simp [List.length_append])]; simpa [List.length_append] using hoi)
          (by rw [hpc2, List.getElem?_append_right (by simp [List.length_append])]; simpa [List.length_append] using hoi)
          ha hrun ih' fun a b _ _ ha' => Rel.post a b (d + 1) (by omega) (by omega) ha'
      · have hnone : (pre ++ (lp.toInstrs ++ post))[oldSt.pc]? = none := by
          rw [← List.append_assoc, hpc1, List.getElem?_append_right (by simp [List.length_append])]
          exact List.getElem?_eq_none (by simp [List.length_append]; omega)
        cases fuel with
        | zero => simp [runSteps] at hrun
        | succ f => simp [runSteps, Backend.step_none setting hnone] at hrun
    | enter hpc1 hpc2 ha =>
      obtain ⟨f1, st1, hlt1, hr1, hpc1', ha1, hc1, hb1⟩ :=
        runInit width setting pre lp post hSafe hpc1 hrun
      exact rel_sim_head width setting pre lp post unrolled hNodupOld hSafe hPost [] unrolled
        rfl hTail hpc1' (by simpa using hpc2) (agree_trans (agree_symm ha1) ha)
        (by simpa using hSafe.loLt) hc1 hb1 hlt1 hr1 ih'
    | iter k before body rest f innerPc hk hunr hBody hRest hin hpc1 hpc2 ha hc hb =>
      by_cases hlt : innerPc < lp.body.length
      · exact rel_sim_iter_step width setting pre lp post unrolled hNodupOld hNodupU hSafe hFresh
          hk hunr hBody hRest hlt hpc1 hpc2 ha hc hb hrun ih'
      · have hlen : innerPc = lp.body.length := by omega
        subst hlen
        obtain ⟨f1, st1, hlt1, hr1, hpc1', ha1, hc1, hb1⟩ :=
          runStepToHead width setting pre lp post hNodupOld hSafe hpc1 hc hrun
        exact rel_sim_head width setting pre lp post unrolled hNodupOld hSafe hPost (before ++ body)
          rest (by rw [hunr, List.append_assoc]) hRest hpc1'
          (by rw [hBody.1]; simp [hpc2, List.length_append]; omega)
          (agree_trans (agree_symm ha1) (agree_mono (scratch_sub lp) ha))
          (by have := hSafe.hiLt; omega) hc1 (fun b hbeq => (hb1 b hbeq).trans (hb b hbeq))
          hlt1 hr1 ih'

end LoopSim

/-- Replacing one safe loop slice by its validated unrolling keeps every return and cost. -/
theorem replaceLoop_keeps {width : Nat} {fn : Fn Nat} {pre : List (Instr Nat)}
    {lp : Loop} {post unrolled : List (Instr Nat)}
    (hPost : ∃ tail, post = .label lp.lExit :: tail)
    (hSafe : LoopSafe width pre lp post)
    (hNodupOld : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hNodupU : (labelsOf unrolled).Nodup)
    (hFresh : ∀ l' ∈ labelsOf unrolled,
      l' ∉ labelsOf (pre ++ lp.toInstrs ++ post) ∧ l' ∉ jumpTargets (pre ++ lp.toInstrs ++ post))
    (hTail : UnrollTail lp 0 (lp.hi - lp.lo) unrolled) :
    Opt.Keeps width (Opt.withCode fn (pre ++ lp.toInstrs ++ post))
      (Opt.withCode fn (pre ++ unrolled ++ post)) := by
  refine Backend.keeps_of_runSteps fun setting st0 steps out hpc0 hrun => ?_
  have hrefl : Agree width (scratch lp) st0 st0 := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have hrel0 : Rel width pre lp post unrolled st0 st0 := by
    cases pre with
    | nil => exact Rel.enter st0 st0 (by simp [hpc0]) (by simp [hpc0]) hrefl
    | cons _ _ => exact Rel.pre st0 st0 (by simp [hpc0]) rfl hrefl
  exact rel_sim width setting pre lp post unrolled hNodupOld hNodupU hSafe hPost hFresh hTail
    steps st0 st0 out hrel0 hrun

private theorem nodup_splice {α : Type} {a b c d : List α}
    (hOld : (a ++ b ++ c).Nodup) (hD : d.Nodup) (hFresh : ∀ x ∈ d, x ∉ a ++ b ++ c) :
    (a ++ d ++ c).Nodup := by
  simp only [List.nodup_append] at hOld ⊢
  refine ⟨⟨hOld.1.1, hD, fun x hxa y hxd heq => hFresh y hxd (by simp [← heq, hxa])⟩, hOld.2.1, ?_⟩
  intro x hxad y hxc heq; subst heq
  rcases List.mem_append.mp hxad with hxa | hxd
  · exact hOld.2.2 x (List.mem_append_left b hxa) x hxc rfl
  · exact hFresh x hxd (by simp [hxc])

theorem checkLoopStep_sound {width : Nat} {fn : Fn Nat} {done : List (Instr Nat)} {lp : Loop}
    {post unrolled : List (Instr Nat)}
    (hPost : ∃ tail, post = .label lp.lExit :: tail)
    (hNodupOld : (labelsOf (done ++ lp.toInstrs ++ post)).Nodup)
    (h : checkLoopStep width done lp post unrolled = .ok ()) :
    Opt.Keeps width (Opt.withCode fn (done ++ lp.toInstrs ++ post))
      (Opt.withCode fn (done ++ unrolled ++ post)) ∧
    (labelsOf (done ++ unrolled ++ post)).Nodup := by
  unfold checkLoopStep at h; dsimp only at h
  iterate 3 (split at h <;> try contradiction)
  rename_i hsafe hnodupU hfresh
  refine ⟨replaceLoop_keeps hPost (loopSafeOk_sound hsafe) hNodupOld hnodupU hfresh
    (checkUnrollTail_sound h), ?_⟩
  simp only [labelsOf_append] at hNodupOld ⊢
  exact nodup_splice hNodupOld hnodupU fun x hx hm => (hfresh x hx).1 (by simpa [labelsOf_append] using hm)

theorem checkFrom_keeps {width : Nat} {fn : Fn Nat}
    (done : List (Instr Nat)) :
    ∀ (oldRest newRest : List (Instr Nat)),
      (labelsOf (done ++ oldRest)).Nodup →
      checkFrom width done oldRest newRest = .ok () →
      Opt.Keeps width (Opt.withCode fn (done ++ oldRest)) (Opt.withCode fn (done ++ newRest))
  | [], [], _, _ => Opt.Keeps.refl _ _
  | [], _ :: _, _, h | _ :: _, [], _, h => by unfold checkFrom at h; contradiction
  | oi :: oldTail, ni :: newTail, hNodup, h => by
    unfold checkFrom at h; dsimp only at h
    have stepHeadKeeps : (if oi == ni then checkFrom width (done ++ [oi]) oldTail newTail
        else .error "instruction mismatch during unrolling validation") = .ok () →
        Opt.Keeps width (Opt.withCode fn (done ++ (oi :: oldTail)))
          (Opt.withCode fn (done ++ (ni :: newTail))) := fun hs => by
      split at hs <;> try contradiction
      obtain rfl := beq_iff_eq.mp ‹_›
      simpa [List.append_assoc] using checkFrom_keeps (fn := fn) (done ++ [oi]) oldTail newTail
        (by simpa [List.append_assoc] using hNodup) hs
    cases hParse : parseLoop (oi :: oldTail) with
    | none => rw [hParse] at h; exact stepHeadKeeps h
    | some pair =>
      obtain ⟨lp, post⟩ := pair
      rw [hParse] at h; dsimp only at h
      split at h
      · split at h
        · rename_i ok
          obtain ⟨hEqLoop, hPost⟩ := parseLoop_eq hParse
          have hSub := List.take_append_drop ((lp.hi - lp.lo) * (lp.body.length + 1)) (ni :: newTail)
          have ⟨hk1, hNodupMid⟩ := checkLoopStep_sound (fn := fn) hPost
            (by simpa [List.append_assoc, hEqLoop] using hNodup) ok
          have hk2 := checkFrom_keeps (fn := fn) (done ++ (ni :: newTail).take _) post
            ((ni :: newTail).drop _) hNodupMid h
          simpa [List.append_assoc, hEqLoop, hSub] using hk1.trans hk2
        · exact stepHeadKeeps h
      · exact stepHeadKeeps h
termination_by oldRest _ _ _ => oldRest.length
decreasing_by
  · simp_all
  · exact parseLoop_length_lt hParse

/-- Every code accepted by `checkUnroll` keeps what `fn` returns (`Opt.Keeps`). -/
theorem checkUnroll_sound {width : Nat} {fn : Fn Nat} {code' : List (Instr Nat)}
    (h : checkUnroll width fn code' = .ok ()) : Opt.Keeps width fn (Opt.withCode fn code') := by
  unfold checkUnroll at h
  split at h
  · rename_i heq
    rw [beq_iff_eq.mp heq]
    exact Opt.Keeps.refl _ _
  · split at h <;> try contradiction
    rename_i hnodup
    exact checkFrom_keeps [] fn.code code' (by simpa using hnodup) h

/-- Unrolling small loops with constant bounds as a validated optimiser pass. -/
def pass (width : Nat) : Opt.Pass width where
  name := "unroll"
  run fn := unrollCode width fn.code
  trust := .validated (checkUnroll width) fun _ _ h => checkUnroll_sound h
  grows := true
  keepsTicks := false
  maxGrowth := some maxTotalGrowth

end Millipede.Backend.Unroll
