module

public import Millipede.Link.CDrive

@[expose] public section

/-!
# One step of the driver at a call of a C function

A call of a C function is the one step of a run of `CStep` that the backend's cases do not cover.
This module proves that step of the driver's laws: from a machine state related to a Lin state at
a C call, the machine runs to a state related to a `CStep` successor, the instructions it runs plus
the new potential are paid by the old potential and the advance of the Lin clock, and the memory
stays in the context `Ctx`.

## Theorem map

- `cCall_step` is the step. It runs the call by `ccallSim`, whose output buffer lies in the data
  region by `cOut_inData_of_step`, turns its target into the `CStep.cCall` state by
  `cStep_cAfter`, pays the call's instructions by `Sel.pot_step` and the declared cost, and keeps
  the context by `X64.run_frame`.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- The machine's run along one call of a C function. Take a program `P` selected on `cPlat`, a
Lin state `s` at a running call of the C function `x ∈ fns` whose code conforms to the C ABI, a
machine state related to `s` with `rsp` 16-aligned and memory in the context `Ctx`, the call's
stack within `bound`, and a Lin step from `s` under every reply. Then there is a `CStep` successor
`s'` of `s` to which the machine runs in at least one instruction, keeping its memory in `Ctx` and
its stack within `bound`. Either `s'` is running, its potential is certified, the instructions
plus the new potential are paid by the old potential and the clock's advance, and `s'` with the
clock of `s` is related to the machine's state; or `s'` and the machine have halted with the same
world and the instructions are paid by the potential and the clock's advance. The proof composes
`ccallSim` with `cStep_cAfter` and `Sel.pot_step`. -/
theorem cCall_step {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {AP : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} {Ctx : Memory → Prop} {bt : Sel.Bottom}
    {lf : RegAlloc.LiveFn} {bound : Nat} {costModel : CostModel} {D : UInt64} {fns : List CFn}
    {Nc : Sel.Cert} (ha : mb.abi = true) (hk : Millipede.X64.KC k c) (hCtx : Stable Ctx)
    (hsel : Millipede.X64.SelectedWith k c mb lf P AP Compile.cPlat) (hwf : P.Wf)
    (hbN : bound ≤ 8 * N)
    (hD : D = (Millipede.X64.conv k c mb Compile.cPlat bt lf).base symTab)
    (hDM : D.toNat + P.mem ≤ 2 ^ 64)
    (hb : Sel.funsOk ((Millipede.X64.counts k c mb (lf.live P) Compile.cPlat).ins P)
      (RegAlloc.retLen P) costModel Nc 0 P.funs = true)
    {oracle : Oracle} {s : Lin.State} {m : MState Regs} {t : Nat} {fn : Lin.Fn}
    {f : Asm.Fn Millipede.X64.arch} {a : UInt64} {j : Nat} {x : CFn} {d : Nat}
    {args : List Flat.ExtArg} {n : Nat} {ag : UInt64}
    (hx : x ∈ fns) (hat : CCallAt P s x d args n) (hf : P.funs[s.fn]? = some fn)
    (hi : fn.code[s.pc]? = some (.ext x.sym x.noreturn d args (some n)))
    (hkind : cSig args = some x.kinds) (hag : symTab x.sym = some ag)
    (habi : x.Abi Ctx D P.mem ag) (hc : Ctx m.mem)
    (hM : Sel.MatchAt (Millipede.X64.conv k c mb Compile.cPlat bt lf) P AP symTab lo N s m fn f a j)
    (hal : (m.regs.gpr .rsp).toNat % 16 = 0) (hp : Sel.PotOk P Nc s)
    (hdep : s.depth (Millipede.X64.conv k c mb Compile.cPlat bt lf).frameModel P +
      8 * ((x.stack - 1) / 8 + 1) ≤ bound)
    (hprog : ∀ r, ∃ s₁, Lin.step costModel D P (Oracle.const r) s = some s₁) :
    ∃ s' n' m', CStep costModel D P fns oracle s s' ∧
      (Sel.M (A := Millipede.X64.arch) Millipede.X64.linux).run oracle (m, t) n' =
        some (m', t + n') ∧ 0 < n' ∧ Ctx m'.mem ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (fun y : MState Regs => (Sel.wa lo N - y.regs.gpr .rsp).toNat ≤ bound) (m, t) n' ∧
      ((s'.world.halted = false ∧ Sel.PotOk P Nc s' ∧
          (n' : Int) + Sel.pot P Nc s' + s.clock ≤ Sel.pot P Nc s + s'.clock ∧
          ∃ s'', ((Millipede.X64.conv k c mb Compile.cPlat bt lf).flex P).R
            { s' with clock := s.clock } s'' ∧ ∃ fn' f' a' j',
            Sel.MatchAt (Millipede.X64.conv k c mb Compile.cPlat bt lf) P AP symTab lo N s'' m' fn' f' a' j') ∨
        (s'.world.halted = true ∧ m'.world = s'.world ∧
          (n' : Int) + s.clock ≤ Sel.pot P Nc s + s'.clock)) := by
  subst hD
  have hh := hat.1
  -- the output buffer and the second-word destination lie in the data region, from a Lin step
  -- under any reply
  obtain ⟨s₀, hs₀⟩ := hprog ⟨0, [], 0⟩
  have hout := cOut_inData_of_step hDM hh hf hi hs₀
  have hhi := cHi_inData_of_step hh hf hi hs₀
  -- the machine runs the call
  obtain ⟨r, es, n', m', hrun, hpos, hcnt, hres, hall⟩ :=
    ccallSim k c mb P AP symTab lo N Ctx bt lf bound ha hk hCtx hsel hwf hbN oracle s m t fn f a j
      x d args n ag hc hM hal hi hkind hag habi hout hhi hdep
  -- the Lin step under the reply, and its potential
  obtain ⟨s₁, hs₁⟩ := hprog r
  obtain ⟨ins, hi', -, hex⟩ := Sel.step_fetch_inv hh hf hs₁
  rw [hi] at hi'; cases hi'
  obtain ⟨hhalt, hrunning⟩ := Sel.pot_step hb hh hf hi hp hex
  obtain ⟨e, hw₁⟩ := step_cCall_world hat hs₁
  let cost := x.costAt args s.frame s.mem
  have heq := cStep_cAfter hat hs₁ es cost
  have hstep : CStep costModel _ P fns oracle s
      { s₁ with world := ⟨s.world.events ++ es, x.noreturn⟩, clock := s₁.clock + cost } :=
    .cCall r es hx hat hkind hs₁
  have hctx : Ctx m'.mem := hCtx _ _ (Millipede.X64.run_frame _ _ _ hrun) hc
  have hn : (n' : Int) ≤ ((Millipede.X64.counts k c mb (lf.live P) Compile.cPlat).ins P s.fn s.pc fn
      (.ext x.sym x.noreturn d args (some n)) : Int) + cost := by exact_mod_cast hcnt
  refine ⟨_, n', m', hstep, hrun, hpos, hctx, hall, ?_⟩
  rcases hres with ⟨hnr, s'', hR, hMa⟩ | ⟨hnr, hw⟩
  · -- the call returns: the potential of the state after the call pays
    have hh₁ : s₁.world.halted = false := by rw [hw₁, hnr]
    obtain ⟨hp₁, hle⟩ := hrunning hh₁
    refine .inl ⟨by simp [hnr], hp₁, ?_, s'', ?_, hMa⟩
    · show (n' : Int) + Sel.pot P Nc s₁ + s.clock ≤ _ + (s₁.clock + cost : Nat)
      push_cast; omega
    · rw [heq]; exact hR
  · -- the call does not return: the halted machine has the successor's world
    have hh₁ : s₁.world.halted = true := by rw [hw₁, hnr]
    have hle := hhalt hh₁
    refine .inr ⟨by simp [hnr], by rw [hw]; rfl, ?_⟩
    show (n' : Int) + s.clock ≤ _ + (s₁.clock + cost : Nat)
    push_cast; omega

end Millipede.Comp.X64
