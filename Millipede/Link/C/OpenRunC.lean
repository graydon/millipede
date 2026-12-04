module

public import Millipede.Target.X64.AbiExtC
public import Millipede.Link.CDriveProof
public import Millipede.Link.OpenRun

@[expose] public section

/-!
# The open run of a module that calls C functions

A module that calls C functions is selected on a platform `Compile.cPlatOf al err`, which accepts a
C call only in a program that passes the alignment check `al`, and a call of a C function is one step of its semantics that the C code answers (`CStep`): Lin's `ext` step under
the C code's reply, with the world extended by the C code's own events and the clock by the
function's declared cost. This file runs one such step of the module's selected code from a machine
state related to the Lin state, below any bottom activation and with any live sets, which is what a
module's run needs beyond the whole-program driver of CDriveProof.

The relation `ORcC` is the open driver's `ORc` on `cPlatOf al err` with the Lin clock left free, because a C
call advances Lin's clock by its declared cost while the machine's relation keeps the clock of the
state before the call. `CArm` bundles the facts about the module's selection that the steps read.

Theorem map.
- `flexL_same`, `flexL_set`, `flexL_clock`, `cStep_flexL`: CDriveProof's lemmas on states equal up
  to dead locations, for any live sets.
- `depth_cCallL`: at a C call the related activations and the call's declared stack fit the need
  of the bottom function.
- `heapOut_cCall`: a C call writes Lin's heap only inside reachable blocks, so it keeps the bytes
  outside the stack window that `extPkgP`'s relation fixes.
- `orcC_own`: a step that is not a C call, by `extPkgP_stepOwn` and `rc_match_with`.
- `cCall_align`: `rsp` is a multiple of 16 at a selected C call, by `abi_align` with `CArm.align`.
- `orcC_cCall`: a C call, by `ccallSim`, whose own-symbol premises come from `CAbi.outside`.
- `orcC_step`: one `CStep` of a module without imports, from the two above.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-! ## States equal up to dead locations, for any live sets -/

/-- States related up to dead locations under the live sets `lf` have the same clock, potential,
certification and stack depth. -/
theorem flexL_same {P : Lin.Prog} {lf : RegAlloc.LiveFn} {Nc : Sel.Cert} {frameModel : FrameModel}
    {a b : Lin.State} (h : (RegAlloc.Live.flex P lf).R a b) :
    b.clock = a.clock ∧ Sel.pot P Nc b = Sel.pot P Nc a ∧ (Sel.PotOk P Nc a ↔ Sel.PotOk P Nc b) ∧
      b.depth frameModel P = a.depth frameModel P := by
  change RegAlloc.Live.R P (lf.live P) a b at h
  cases hl : lf.live P with
  | none => rw [hl] at h; cases h; exact ⟨rfl, rfl, Iff.rfl, rfl⟩
  | some lv =>
    rw [hl] at h
    obtain ⟨i1, i2, i3⟩ := stackRel_same (N := Nc) (frameModel := frameModel) _ _ _ h.stack
    refine ⟨h.clock, ?_, ?_, ?_⟩
    · simp only [Sel.pot, h.fn, h.pc, i1]
    · simp only [Sel.PotOk, h.fn, h.pc, i2]
    · simp only [Lin.State.depth, h.fn, i3]

/-- Setting the same world and clock in two states related up to dead locations under the live
sets `lf` keeps them related. -/
theorem flexL_set {P : Lin.Prog} {lf : RegAlloc.LiveFn} {a b : Lin.State}
    (h : (RegAlloc.Live.flex P lf).R a b) (w : World) (cl : Nat) :
    (RegAlloc.Live.flex P lf).R { a with world := w, clock := cl } { b with world := w, clock := cl } := by
  change RegAlloc.Live.R P (lf.live P) a b at h
  change RegAlloc.Live.R P (lf.live P) _ _
  cases hl : lf.live P with
  | none => rw [hl] at h; cases h; rfl
  | some lv => rw [hl] at h; exact ⟨h.fn, h.pc, h.mem, rfl, rfl, h.frame, h.stack, h.blocks⟩

/-- Setting the same clock in two states related up to dead locations under the live sets `lf`
keeps them related. -/
theorem flexL_clock {P : Lin.Prog} {lf : RegAlloc.LiveFn} {a b : Lin.State}
    (h : (RegAlloc.Live.flex P lf).R a b) (cl : Nat) :
    (RegAlloc.Live.flex P lf).R { a with clock := cl } { b with clock := cl } := by
  change RegAlloc.Live.R P (lf.live P) a b at h
  change RegAlloc.Live.R P (lf.live P) _ _
  cases hl : lf.live P with
  | none => rw [hl] at h; cases h; rfl
  | some lv => rw [hl] at h; exact ⟨h.fn, h.pc, h.mem, h.world, rfl, h.frame, h.stack, h.blocks⟩

/-- A `CStep` of a state `b` is matched by a `CStep` of a state `a` that differs from `b` only in
locations dead under the live sets `lf`, when `a` takes a Lin step under every oracle, and the
successors differ only in dead locations. Both calls make one event, so they cost the same. -/
theorem cStep_flexL {costModel : CostModel} {P : Lin.Prog} {lf : RegAlloc.LiveFn} {fns : List CFn}
    {oracle : Oracle} {a b b' : Lin.State} (hR : (RegAlloc.Live.flex P lf).R a b)
    (hprog : ∀ o, ∃ a₁, Lin.step costModel P o a = some a₁) (h : CStep costModel P fns oracle b b') :
    ∃ a', CStep costModel P fns oracle a a' ∧ (RegAlloc.Live.flex P lf).R a' b' := by
  obtain ⟨hfn, hpc, hw⟩ := (RegAlloc.Live.flex P lf).same hR
  cases h with
  | lin hnc hs =>
    obtain ⟨a₁, ha⟩ := hprog oracle
    obtain ⟨b₁, hb, hR₁⟩ := (RegAlloc.Live.flex P lf).step hR ha
    rw [hs] at hb; cases hb
    refine ⟨a₁, .lin (fun hh fn hf sym nr d args n hi => ?_) ha, hR₁⟩
    exact hnc (by rw [hw]; exact hh) fn (by rw [hfn]; exact hf) sym nr d args n (by rw [hpc]; exact hi)
  | cCall r es hx hat hk hs =>
    rename_i s₁ x d args n
    obtain ⟨a₁, ha⟩ := hprog (Oracle.const r)
    obtain ⟨b₁, hb, hR₁⟩ := (RegAlloc.Live.flex P lf).step hR ha
    rw [hs] at hb; cases hb
    have hatA : CCallAt P a x d args n := by
      obtain ⟨hh, fn, hf, hi⟩ := hat
      exact ⟨by rw [← hw]; exact hh, fn, by rw [← hfn]; exact hf, by rw [← hpc]; exact hi⟩
    -- the two calls have the same event, so the same declared cost
    obtain ⟨ra, hwa⟩ := step_cCall_world hatA ha
    obtain ⟨rb, hwb⟩ := step_cCall_world hat hs
    have hw₁ := ((RegAlloc.Live.flex P lf).same hR₁).2.2
    rw [hwa, hwb, hw] at hw₁
    have hev := (List.append_cancel_left (World.mk.inj hw₁).1)
    simp only [List.cons.injEq, and_true] at hev
    have hcost := costAt_eq_of_event hev
    have hcl := (flexL_same (Nc := fun _ _ => none) (frameModel := Millipede.X64.frameModel) hR₁).1
    refine ⟨_, .cCall r es hx hatA hk ha, ?_⟩
    have := flexL_set hR₁ ⟨a.world.events ++ es, x.noreturn⟩ (a₁.clock + x.costAt args a.frame a.mem)
    rw [hw, hcl, hcost]
    exact this

/-! ## The stack and the heap at a C call -/

/-- At a C call the stack of the related activations and the call's declared stack fit the need of
the bottom function, on any platform, below any bottom activation and with any live sets. -/
theorem depth_cCallL {k c : Nat} {mb : Sel.Flags} {pl : Millipede.X64.Plat} {bt : Sel.Bottom}
    {lf : RegAlloc.LiveFn} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : MState Regs} {fn : Lin.Fn}
    {f : Asm.Fn Millipede.X64.arch} {a : UInt64} {j : Nat}
    (hM : Sel.MatchAt (Millipede.X64.conv k c mb pl bt lf) P A symTab lo N s m fn f a j)
    {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg} {n : Nat}
    (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n))) :
    s.depth (Millipede.X64.frameModel.words k c) P + cCallStack (some n) ≤
      (Millipede.X64.conv k c mb pl bt lf).need P := by
  have h1 := Lin.bchain_le (Millipede.X64.frameModel.words k c) P _ s.stack s.fn hM.chain
  have h2 := Lin.needs_get (Millipede.X64.frameModel.words k c) P.funs s.fn fn hM.hfn
  have h3 := Lin.cStack_le_callMax ((Lin.needs (Millipede.X64.frameModel.words k c) P.funs).take s.fn)
    fn.code _ (List.mem_of_getElem? hi)
  have h4 : P.frameBytes (Millipede.X64.frameModel.words k c) s.fn =
      (Millipede.X64.frameModel.words k c).frame fn.frame + 8 * fn.dataW := by
    simp [Lin.Prog.frameBytes, hM.hfn]
  have h6 : (Lin.Instr.ext sym nr d args (some n)).cStack = cCallStack (some n) := rfl
  simp only [List.getD_eq_getElem?_getD, h2, Option.getD_some, Lin.fnNeed] at h1
  simp only [Lin.State.depth, h4, Sel.Conv.need, List.getD_eq_getElem?_getD]
  exact Nat.le_trans (by omega) h1

/-- The first output buffer of a call receives at most the first capacity. -/
theorem fitOut_head_le : ∀ (caps : List Nat) (bss : List (List UInt8)) (cap : Nat),
    caps.head? = some cap → ((fitOut caps bss).headD []).length ≤ cap
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by simp [fitOut]
  | c :: _, bs :: _, cap, h => by
    simp only [List.head?_cons, Option.some.injEq] at h; subst h
    simp [fitOut]; omega

/-- A call of the C function `x` writes Lin's heap only inside reachable blocks: its output buffer
and its second-word destination lie in them, as Lin's check of the call's buffers says. So when
the reachable blocks lie in the stack window, the heap after the call keeps every byte outside the
window that the heap before it holds. -/
theorem heapOut_cCall {lo N : Nat} {m₀ : Millipede.X64.State} {s : Lin.State} {x : CFn} {d : Nat}
    {args : List Flat.ExtArg} {r : Reply} {es : List Event} (hN : lo + 8 * N < 2 ^ 64)
    (hk : cSig args = some x.kinds) (hmo : Lin.extMemOk s.blocks s.frame args = true)
    (hin : ∀ blk ∈ s.blocks.reach, lo ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N)
    (hH : Millipede.X64.HeapOut lo N m₀ s.mem) :
    Millipede.X64.HeapOut lo N m₀ (cAfter s d (cOutcome x s args r es)).mem := by
  intro y hy
  rw [← hH y hy]
  show (Flat.extRun (Oracle.const r) x.sym x.noreturn args s.frame s.mem s.world).2.1 y = s.mem y
  obtain ⟨-, hc2⟩ := extCaps_sig s.frame args x.kinds hk
  unfold Flat.extRun
  split
  · split
    · rfl
    · -- the second result word is stored in a reachable block
      rename_i a hha
      obtain ⟨blk, hb, hd⟩ := List.any_eq_true.1 (extHi_holds hmo hha)
      exact Sel.store_outside _ .w64 _ _ _ fun hr => hy (Millipede.X64.inWin_of hN (hin blk hb) hd hr)
  · -- the output buffer's bytes, at most its capacity, lie in a reachable block
    rename_i p q ho
    obtain ⟨blk, hb, hd⟩ := List.any_eq_true.1 (extOut_holds hmo ho)
    show (Flat.Heap.writeBytes _ _ _) y = _
    rw [← Sel.hwrite_eq]
    refine Sel.hwrite_apart _ _ _ _ fun i hil e => hy (Millipede.X64.inWin_of hN (hin blk hb) hd ?_)
    have hle := Nat.lt_of_lt_of_le hil (fitOut_head_le _ _ _ (hc2 p q ho))
    simp only [Lin.inDataN, decide_eq_true_eq] at hd
    have := hin blk hb
    subst e
    simp only [Memory.InRange]
    rw [show p.eval s.frame + UInt64.ofNat i - p.eval s.frame = UInt64.ofNat i by
      first | grind | simp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## The relation and the steps -/

section Arm
variable {al : Lin.Prog → Bool} {err : String} {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {costModel : CostModel} {Ct : Sel.Cert} {bt : Sel.Bottom} {fns : List CFn}

/-- x64's convention on the platform `(Compile.cPlatOf al err)` below the bottom activation `bt`, with the live
sets `lf`. -/
abbrev cConv (al : Lin.Prog → Bool) (err : String) (k c : Nat) (mb : Sel.Flags) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) :
    Sel.Conv Millipede.X64.arch :=
  Millipede.X64.conv k c mb (Compile.cPlatOf al err) bt lf

/-- `extPkgP` on the platform `(Compile.cPlatOf al err)`. -/
noncomputable abbrev cExtPkg (al : Lin.Prog → Bool) (err : String) (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) :
    Sel.SimPkg (A := Millipede.X64.arch) Millipede.X64.linux P :=
  Millipede.X64.extPkgP (Compile.cPlatOf al err) k c mb P A symTab lo N bt lf

variable (al err k c mb P A symTab lo N lf Ctx costModel Ct bt fns) in
/-- What the steps of a module selected on `cPlatOf al err` read of it (proof-only evidence): the selection
with the live sets `lf`, the budget of the certificate `Ct`, a stack region with room for the
bottom function's need and aligned so that every C call is made with `rsp` a multiple of 16, code in
every function, and C functions `fns` that conform to the C ABI outside the module's code. -/
structure CArm : Prop where
  /-- the register counts are within x64's -/
  kc : Millipede.X64.KC k c
  /-- `A` is the selection of `P` on `cPlatOf al err` with the live sets `lf` -/
  sel : Millipede.X64.SelectedWith k c mb lf P A (Compile.cPlatOf al err)
  /-- `P` is well formed -/
  wf : P.Wf
  /-- every certified position passes its local budget check -/
  budget : Sel.funsOk ((Millipede.X64.counts k c mb (lf.live P) (Compile.cPlatOf al err)).ins P)
    (RegAlloc.retLen P) costModel Ct 0 P.funs = true
  /-- the context survives every machine step -/
  stable : Stable Ctx
  /-- the stack region has room for the bottom function's need -/
  room : (cConv al err k c mb bt lf).need P ≤ 8 * N
  /-- the top of the stack region is aligned to 16 bytes -/
  top : (lo + 8 * N) % 16 = 0
  /-- when `P` passes the platform's check of alignment, which the selector asks before it accepts a
  C call, every callee that makes a call returns and the bottom function returns exactly when an
  outside caller entered it -/
  align : al P = true → Millipede.X64.CalleesReturn P ∧ Millipede.X64.BotParity P bt
  /-- every function has code, as in a module without imports -/
  code : ∀ g, Sel.HasCode P g
  /-- every function selects to code of positive size -/
  size : Sel.CodeSized P A
  /-- the C functions conform to the C ABI and lie outside the module's code -/
  abi : CAbi symTab Ctx (CodeAt A symTab) fns

variable (al err k c mb P A symTab lo N lf Ctx Ct bt) in
/-- The open driver's relation for a module selected on `cPlatOf al err` (proof-only): a running state
related, at some clock, by `cExtPkg` to the machine's state, with its potential certified and the
machine's memory in the context, or halted states with one world and potential `0`. The clock is
free because a C call advances Lin's clock by its declared cost. -/
def ORcC (oracle : Oracle) (m₀ : MState Regs) (s : Lin.State) (t : Millipede.X64.M.State) (q : Int) :
    Prop :=
  (∃ cl : Nat, (cExtPkg al err k c mb P A symTab lo N bt lf).Match oracle m₀ { s with clock := cl } t ∧
      Sel.PotOk P Ct s ∧ q = Sel.pot P Ct s ∧ Ctx t.1.mem) ∨
    (s.world.halted = true ∧ t.1.world = s.world ∧ q = 0)

/-- One step of the module's own code that is not a call of a C function, from states related by
`ORcC` with the machine's stack within the bound, is matched by machine steps to states related by
`ORcC`, paid by the potential and the clock's advance, every machine state within the bound. A run
of no instruction decreases the ticks ahead. A running state steps from the related state's clock
(`step_clock`) by `extPkgP_stepOwn`, and a halted machine steps in place. -/
theorem orcC_own (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct bt fns) {oracle : Oracle}
    {m₀ : MState Regs} {s s' : Lin.State} {t : Millipede.X64.M.State} {q : Int}
    (hR : ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q)
    (hsp : (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk t.1)
    (hnc : s.world.halted = false → ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr d args n,
      fn.code[s.pc]? ≠ some (.ext sym nr d args (some n)))
    (hs : Lin.step costModel P oracle s = some s') :
    ∃ n t' q', Millipede.X64.M.run oracle t n = some t' ∧
      ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk t n ∧
      (n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) := by
  obtain ⟨m, cy⟩ := t
  rcases hR with ⟨cl, hM, hp, rfl, hc⟩ | ⟨hh, hw, hq⟩
  · -- a running state: the backend's step from the related state's clock
    have hh : s.world.halted = false := (Sel.pkg_run _ _ _ _ hM.1).1
    have hs₀ := step_clock cl hs
    have hmono := (Lin.step_mono _ _ _ _ _ hs).2
    obtain ⟨n, t', q', hrun', hR', hle, hall, -, hprog⟩ :=
      rc_match_with (S := cExtPkg al err k c mb P A symTab lo N bt lf)
        (fun n => n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s)
        (fun o m₀ s t h => Sel.pkg_run o m₀ s t h.1) H.budget hM hp hs₀ (by
          obtain ⟨n, m', h1, h2, h3, h4, h5, -⟩ := Millipede.X64.extPkgP_stepOwn H.kc
            (Millipede.X64.platOk_linuxC true al err) ⟨rfl, rfl⟩ H.sel H.wf H.size
            (by exact H.room) trivial cy hM hs₀ (fun _ g _ _ _ _ => H.code g) (hnc hh)
          exact ⟨n, m', h1, h2, h3, h4, h5, h3⟩)
    refine ⟨n, t', q', hrun', ?_, ?_, hall, hprog⟩
    · rcases hR' with ⟨hM', hp', hq'⟩ | ⟨hh', hw', hq'⟩
      · exact .inl ⟨_, hM', hp', hq', H.stable _ _ (Millipede.X64.run_frame n _ _ hrun') hc⟩
      · exact .inr ⟨hh', hw', hq'⟩
    · have hpot : Sel.pot P Ct { s with clock := cl } = Sel.pot P Ct s := rfl
      simp only at hle
      push_cast at hle ⊢
      omega
  · -- a halted machine steps in place
    have hs' : s' = s := by
      rw [Lin.step_halted _ _ _ _ hh] at hs; exact (Option.some.inj hs).symm
    subst hs'
    have hm := Sel.M_step_halted (A := Millipede.X64.arch) (abi := Millipede.X64.linux)
      (oracle := oracle) (t := (m, cy)) (by show m.world.halted = true; rw [hw]; exact hh)
    exact ⟨1, (m, cy), q, Sem.run_one hm, .inr ⟨hh, hw, hq⟩, by simp,
      Sel.RunAll.one hsp hm hsp, fun h => absurd h (by omega)⟩

/-- Under the convention on `cPlatOf al err`, `rsp` is a multiple of 16 at a selected call of a C
function: the selector accepted the call only because `P` passes `al`, which `CArm.align` turns into
the hypotheses of `abi_align`. -/
theorem cCall_align (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct bt fns)
    {u : Lin.State} {m : MState Regs} {fn : Lin.Fn} {f : Asm.Fn Millipede.X64.arch} {a : UInt64}
    {j : Nat} {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg} {n : Nat}
    (hM : Sel.MatchAt (cConv al err k c mb bt lf) P A symTab lo N u m fn f a j)
    (hi : fn.code[u.pc]? = some (.ext sym nr d args (some n))) :
    (m.regs.gpr .rsp).toNat % 16 = 0 := by
  -- the selector's block of the call shows that `P` passes `al`
  obtain ⟨b, hC⟩ := Sel.ctx_of Millipede.X64.asmLaws H.sel.sel H.wf hM hi
  obtain ⟨dd, hsi, -⟩ := hC.instr
  have hsi' : Millipede.X64.selInstr k c mb (lf.live P) P u.fn u.pc fn (.ext sym nr d args (some n))
      (Compile.cPlatOf al err) = .ok (b, dd) := hsi
  obtain ⟨hcr, hbot⟩ := H.align (Millipede.X64.alignOk_of_selInstr hsi')
  exact Millipede.X64.abi_align H.top hcr hbot hM (.inr ⟨_, _, _, _, _, _, hi⟩)

/-- The machine's run along one call of a C function, from a Lin state `u` that the machine matches
on `cPlatOf al err` below the bottom activation `bt`. Take `u` at a running call of the C function `x ∈ fns`,
matched by a machine state in the module's machine run whose memory is in the context, with `u`'s
potential certified, Lin's heap outside the stack window that of `m₀`, and a Lin step from `u` under
every reply. Then there is a `CStep` successor `u'` of `u` to which the machine runs in at least one
instruction, keeping its memory in the context and its stack within the bound. Either `u'` is
running, its potential is certified and pays with the clock's advance, and `u'` at `u`'s clock is
related to a matched state in the run whose heap outside the window is still `m₀`'s, or both have
halted with one world. The proof is CDriveProof's `cCall_step` with the alignment from `cCall_align`
and the heap from `heapOut_cCall`. -/
theorem cCall_stepL (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct bt fns)
    {oracle : Oracle} {m₀ : MState Regs} {u : Lin.State} {m : MState Regs} {t : Nat} {fn : Lin.Fn}
    {f : Asm.Fn Millipede.X64.arch} {a : UInt64} {j : Nat} {x : CFn} {d : Nat}
    {args : List Flat.ExtArg} (hx : x ∈ fns) (hat : CCallAt P u x d args x.stack)
    (hf : P.funs[u.fn]? = some fn) (hi : fn.code[u.pc]? = some (.ext x.sym x.noreturn d args (some x.stack)))
    (hkind : cSig args = some x.kinds) (hc : Ctx m.mem)
    (hM : Sel.MatchAt (cConv al err k c mb bt lf) P A symTab lo N u m fn f a j)
    (hRA : Sel.RunAt Millipede.X64.linux
      (Sel.ownRun Millipede.X64.linux (cConv al err k c mb bt lf) P A symTab oracle m₀) u (m, t))
    (hp : Sel.PotOk P Ct u) (hH : Millipede.X64.HeapOut lo N m₀ u.mem)
    (hprog : ∀ r, ∃ u₁, Lin.step costModel P (Oracle.const r) u = some u₁) :
    ∃ u' n' m', CStep costModel P fns oracle u u' ∧ MX.run oracle (m, t) n' = some (m', t + n') ∧
      0 < n' ∧ Ctx m'.mem ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (cConv al err k c mb bt lf) P lo N) (m, t) n' ∧
      ((u'.world.halted = false ∧ Sel.PotOk P Ct u' ∧
          (n' : Int) + Sel.pot P Ct u' + u.clock ≤ Sel.pot P Ct u + u'.clock ∧
          ∃ s'', (RegAlloc.Live.flex P lf).R { u' with clock := u.clock } s'' ∧
            Millipede.X64.HeapOut lo N m₀ s''.mem ∧
            Sel.RunAt Millipede.X64.linux (Sel.ownRun Millipede.X64.linux
              (cConv al err k c mb bt lf) P A symTab oracle m₀) s'' (m', t + n') ∧
            ∃ fn' f' a' j', Sel.MatchAt (cConv al err k c mb bt lf) P A symTab lo N s'' m' fn' f' a' j') ∨
        (u'.world.halted = true ∧ m'.world = u'.world ∧
          (n' : Int) + u.clock ≤ Sel.pot P Ct u + u'.clock)) := by
  have hh := hat.1
  -- the C function's address, outside the module's code
  obtain ⟨ag, hag⟩ := Option.isSome_iff_exists.mp (H.abi.placed x hx)
  have hnot := H.abi.outside x hx ag hag
  -- the call's stack fits the bottom function's need, which the stack region holds
  have hdep : u.depth (cConv al err k c mb bt lf).frameModel P + 8 * ((x.stack - 1) / 8 + 1) ≤
      (cConv al err k c mb bt lf).need P + (cConv al err k c mb bt lf).win :=
    Nat.le_trans (depth_cCallL hM hi) (Nat.le_add_right _ _)
  have hbN : (cConv al err k c mb bt lf).need P + (cConv al err k c mb bt lf).win ≤ 8 * N := H.room
  -- the call's buffers lie in live blocks, which Lin's step checks
  obtain ⟨u₀, hu₀⟩ := hprog ⟨0, [], 0⟩
  obtain ⟨ins, hi', hmo, -⟩ := Sel.step_fetch_inv hh hf hu₀
  rw [hi] at hi'; cases hi'
  have hmo' : Lin.extMemOk u.blocks u.frame args = true := by
    first | exact hmo | simpa [Lin.Instr.memOk] using hmo
  -- the machine runs the call
  obtain ⟨r, es, n', m', hrun, hpos, hcnt, hres, hall, -⟩ :=
    ccallSim k c mb al err P A symTab lo N Ctx (CodeAt A symTab) bt lf _ H.kc H.stable H.sel H.wf hbN
      oracle m₀ u m t fn f a j x d args x.stack ag hc hM hRA
      (cCall_align H hM hi) hi hkind
      hmo' hag (H.abi.abi x hx ag hag) (fun _ h => codeAt_of_ownSite h) hnot
      (ownSym_ne H.code H.size hnot) hdep
  -- the Lin step under the reply, and its potential
  obtain ⟨u₁, hu₁⟩ := hprog r
  obtain ⟨ins, hi', -, hex⟩ := Sel.step_fetch_inv hh hf hu₁
  rw [hi] at hi'; cases hi'
  obtain ⟨hhalt, hrunning⟩ := Sel.pot_step H.budget hh hf hi hp hex
  obtain ⟨e, hw₁⟩ := step_cCall_world hat hu₁
  let cost := x.costAt args u.frame u.mem
  have heq := cStep_cAfter hat hu₁ es cost
  have hstep : CStep costModel P fns oracle u
      { u₁ with world := ⟨u.world.events ++ es, x.noreturn⟩, clock := u₁.clock + cost } :=
    .cCall r es hx hat hkind hu₁
  have hctx : Ctx m'.mem := H.stable _ _ (Millipede.X64.run_frame _ _ _ hrun) hc
  have hn : (n' : Int) ≤ ((Millipede.X64.counts k c mb (lf.live P) (Compile.cPlatOf al err)).ins P u.fn u.pc fn
      (.ext x.sym x.noreturn d args (some x.stack)) : Int) + cost := by exact_mod_cast hcnt
  refine ⟨_, n', m', hstep, hrun, hpos, hctx, hall, ?_⟩
  rcases hres with ⟨hnr, s'', hR, hRA', hMa⟩ | ⟨hnr, hw⟩
  · -- the call returns: the potential of the state after the call pays
    have hh₁ : u₁.world.halted = false := by rw [hw₁, hnr]
    obtain ⟨hp₁, hle⟩ := hrunning hh₁
    have hwin : lo + 8 * N < 2 ^ 64 := by have := hM.region.top; omega
    refine .inl ⟨by simp [hnr], hp₁, ?_, s'', ?_, ?_, hRA', hMa⟩
    · show (n' : Int) + Sel.pot P Ct u₁ + u.clock ≤ _ + (u₁.clock + cost : Nat)
      push_cast; omega
    · rw [heq]; exact hR
    · -- the call writes Lin's heap only inside the window
      rw [Millipede.X64.flex_memP hR]
      exact heapOut_cCall hwin hkind hmo' (Millipede.X64.reach_win_ofP hM) hH
  · -- the call does not return: the halted machine has the successor's world
    have hh₁ : u₁.world.halted = true := by rw [hw₁, hnr]
    have hle := hhalt hh₁
    refine .inr ⟨by simp [hnr], by rw [hw]; rfl, ?_⟩
    show (n' : Int) + u.clock ≤ _ + (u₁.clock + cost : Nat)
    push_cast; omega

/-- The C arm of the open step. From a running state `s` at a call of a C function, related by
`ORcC` to the machine state `t` at potential `q`, that takes a Lin step under every oracle, the
machine runs at least one instruction to a state related by `ORcC` to a `CStep` successor of `s`,
paid by `q` and the clock's advance, keeping the stack within the bound. The proof runs the call
from the related state by `cCall_stepL` and carries its `CStep` back to `s` by `cStep_flexL` and
`cStep_clock`. -/
theorem orcC_cCall {exts : List (String × CExt)} (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct bt fns)
    (hC : CFnsOf exts P fns) {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State}
    {t : Millipede.X64.M.State} {q : Int}
    (hprog : ∀ o, ∃ s₁, Lin.step costModel P o s = some s₁)
    (hR : ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q) (hh : s.world.halted = false)
    {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn) {sym : String} {nr : Bool} {d : Nat}
    {args : List Flat.ExtArg} {n : Nat} (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n))) :
    ∃ s' e t' q', CStep costModel P fns oracle s s' ∧ MX.run oracle t e = some t' ∧
      ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk t e ∧ 0 < e := by
  -- the C function of the call and its kinds
  have hmf := List.mem_of_getElem? hf
  have hmi := List.mem_of_getElem? hi
  obtain ⟨x, hx, hsym, hnr, hsig⟩ := hC.calls fn hmf sym nr d args n hmi
  have hstk := hC.stack fn hmf sym nr d args n hmi x hx hsym
  have hkind : cSig args = some x.kinds := hsig
  subst hsym hnr hstk
  -- the related state
  obtain ⟨m, τ⟩ := t
  rcases hR with ⟨cl, ⟨⟨hd, u, hRu, hRA, fnu, f, a, j, hMu⟩, hH⟩, hp, rfl, hc⟩ | ⟨hh', -, -⟩
  rotate_left
  · rw [hh] at hh'; cases hh'
  obtain ⟨hfnu, hpcu, hwu⟩ := (RegAlloc.Live.flex P lf).same hRu
  obtain ⟨hclu, hpotu, hpoku, -⟩ :=
    flexL_same (Nc := Ct) (frameModel := Millipede.X64.frameModel.words k c) hRu
  have hfu : P.funs[u.fn]? = some fn := by rw [hfnu]; exact hf
  have hiu : fn.code[u.pc]? = some (.ext x.sym x.noreturn d args (some x.stack)) := by
    rw [hpcu]; exact hi
  obtain rfl : fnu = fn := by have h := hMu.hfn; rw [hfu] at h; exact (Option.some.inj h).symm
  have hat : CCallAt P u x d args x.stack := ⟨by rw [hwu]; exact hh, fnu, hfu, hiu⟩
  have hHu : Millipede.X64.HeapOut lo N m₀ u.mem := by
    rw [Millipede.X64.flex_memP hRu]; exact hH
  -- Lin steps from the related state under every oracle
  have hprogu : ∀ o, ∃ u₁, Lin.step costModel P o u = some u₁ := fun o => by
    obtain ⟨s₁, h₁⟩ := hprog o
    obtain ⟨u₁, hu₁, -⟩ := (RegAlloc.Live.flex P lf).step hRu (step_clock cl h₁)
    exact ⟨u₁, hu₁⟩
  -- the call
  obtain ⟨s', n', m', hst, hrun, hpos, hctx', hall, hres⟩ :=
    cCall_stepL H hx hat hfu hiu hkind hc hMu hRA (hpoku.1 hp) hHu (fun r => hprogu (Oracle.const r))
  -- the step carried back to the run's state
  obtain ⟨a', hstA, hRA'⟩ :=
    cStep_flexL hRu (fun o => let ⟨_, h₁⟩ := hprog o; ⟨_, step_clock cl h₁⟩) hst
  have hstS := cStep_clock s.clock hstA
  have hle := hstA.clock_le
  obtain ⟨hcla, hpota, hpoka, -⟩ :=
    flexL_same (Nc := Ct) (frameModel := Millipede.X64.frameModel.words k c) hRA'
  obtain ⟨-, -, hwa⟩ := (RegAlloc.Live.flex P lf).same hRA'
  have hclu' : u.clock = cl := hclu
  have hle' : cl ≤ a'.clock := hle
  have hpotu' : Sel.pot P Ct u = Sel.pot P Ct { s with clock := cl } := hpotu
  have hs : { { s with clock := cl } with clock := s.clock } = s := rfl
  rw [hs] at hstS
  have hcl0 : ({ s with clock := cl } : Lin.State).clock = cl := rfl
  have hpot0 : Sel.pot P Ct { s with clock := cl } = Sel.pot P Ct s := rfl
  rcases hres with ⟨hnr, hpok', hacc, s'', hRs'', hHs'', hRA'', fn', f', a'', j', hM'⟩ | ⟨hnr, hw', hacc⟩
  · -- the call returns: the successor is matched up to dead locations
    rw [hclu'] at hRs''
    have hR2 := (RegAlloc.Live.flex P lf).trans (flexL_clock hRA' cl) hRs''
    have hmem := Millipede.X64.flex_memP (pl := (Compile.cPlatOf al err)) (k := k) (c := c) (mb := mb)
      (bt := bt) hR2
    refine ⟨_, n', (m', τ + n'), Sel.pot P Ct s', hstS, hrun,
      .inl ⟨cl, ⟨⟨hd, s'', hR2, hRA'', fn', f', a'', j', hM'⟩, by rw [hmem] at hHs''; exact hHs''⟩,
        hpoka.2 hpok', hpota, hctx'⟩, ?_, hall, hpos⟩
    have := hcla; dsimp only at hacc this ⊢; push_cast; omega
  · -- the call does not return: both have halted with the same world
    refine ⟨_, n', (m', τ + n'), 0, hstS, hrun, .inr ⟨?_, ?_, rfl⟩, ?_, hall, hpos⟩
    · show a'.world.halted = true; rw [← hwa]; exact hnr
    · show m'.world = a'.world; rw [← hwa]; exact hw'
    · have := hcla; dsimp only at hacc this ⊢; push_cast; omega

/-- One step of a module without imports that calls C functions: from states related by `ORcC`,
with the machine's stack within the bound and a Lin step from `s` under every oracle, the machine
runs to a state related by `ORcC` to a `CStep` successor of `s`, paid by the potential and the
clock's advance, every machine state within the bound, and a run of no instruction decreases the
ticks ahead. A call of a C function is `orcC_cCall`,
and every other step, including the step of a halted state, is `orcC_own`. -/
theorem orcC_step {exts : List (String × CExt)} (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct bt fns)
    (hC : CFnsOf exts P fns) {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State}
    {t : Millipede.X64.M.State} {q : Int}
    (hR : ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q)
    (hsp : (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk t.1)
    (hprog : ∀ o, ∃ s₁, Lin.step costModel P o s = some s₁) :
    ∃ s' e t' q', CStep costModel P fns oracle s s' ∧ MX.run oracle t e = some t' ∧
      ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk t e ∧ (e = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) := by
  -- a running call of a C function
  by_cases hcall : s.world.halted = false ∧ ∃ fn, P.funs[s.fn]? = some fn ∧
      ∃ sym nr d args n, fn.code[s.pc]? = some (.ext sym nr d args (some n))
  · obtain ⟨hh, fn, hf, sym, nr, d, args, n, hi⟩ := hcall
    obtain ⟨s', e, t', q', h1, h2, h3, h4, h5, h6⟩ := orcC_cCall H hC hprog hR hh hf hi
    exact ⟨s', e, t', q', h1, h2, h3, h4, h5, fun h => absurd h (by omega)⟩
  · -- every other step is Lin's step under the machine's oracle
    have hnc : s.world.halted = false → ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr d args n,
        fn.code[s.pc]? ≠ some (.ext sym nr d args (some n)) :=
      fun hh fn hf sym nr d args n hi => hcall ⟨hh, fn, hf, sym, nr, d, args, n, hi⟩
    obtain ⟨s', hs⟩ := hprog oracle
    obtain ⟨e, t', q', h1, h2, h3, h4, h5⟩ := orcC_own H hR hsp hnc hs
    exact ⟨s', e, t', q', .lin (fun hh fn hf sym nr d args n hi => absurd hi (hnc hh fn hf sym nr d args n))
      hs, h1, h2, h3, h4, h5⟩

end Arm

end Millipede.Comp.X64
