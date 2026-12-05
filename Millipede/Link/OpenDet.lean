module

public import Millipede.Link.OpenLin

@[expose] public section

/-!
# The end of an open run

The open semantics of a module is deterministic, so a run from one state reaches at most one state
at which it stops. A run stops at a halted state, which stutters, or at `ret` of the function it
entered with nothing suspended, where no step is defined. `ofinal_unique` proves that two runs from
one state that both reach such a state reach the same one.

Two runs whose entry frames differ only at locations dead at the entry also end alike. The
relation `ORel` holds between two states that agree on every live location, or that have both
halted with one world, memory, clock and block state. It survives each step of the open semantics
when each import reads only the argument words of the locations live at its entry and returns as many words
as its stub when it does not halt. `oreturns_unique` combines the two facts: the open calls of one
function from two such frames end with the same clock, memory and world, and with the same returned
words unless they halt.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-! ## States related up to dead locations -/

/-- Two Lin states related up to dead locations pass the same argument word for each location live
at the callee's entry. -/
theorem args_flex {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets}
    (hck : ∀ lv, lvo = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true)
    {s u : Lin.State} (hR : RegAlloc.Live.R P lvo s u) {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn)
    {g d : Nat} {args : List Flat.Operand} (hi : fn.code[s.pc]? = some (.call g args d)) :
    ∀ x, RegAlloc.Live.liveIn lvo g 0 x = true →
      (args.map (Flat.Operand.eval s.frame)).getD x 0 = (args.map (Flat.Operand.eval u.frame)).getD x 0 := by
  cases lvo with
  | none =>
    simp only [RegAlloc.Live.R] at hR
    subst hR
    exact fun _ _ => rfl
  | some lv =>
    simp only [RegAlloc.Live.R] at hR
    have hc := RegAlloc.checked_of (hck lv rfl)
    obtain ⟨fn', hf', hok⟩ := hc.fn s.fn fn hf
    rw [hf] at hf'; cases hf'
    obtain ⟨-, -, -, hk⟩ := RegAlloc.fnOk_spec hok
    obtain ⟨ins', hi', hins⟩ := hk s.pc _ hi
    rw [hi] at hi'; cases hi'
    simp only [RegAlloc.instrOk, Bool.and_eq_true, beq_iff_eq] at hins
    have hargs := RegAlloc.argsOk_agree hR.frame hins.1.2
    rw [RegAlloc.mapOf_idMaps] at hargs
    intro x hx
    have := hargs (x, x) (List.mem_map.2 ⟨x, by simpa [RegAlloc.Live.liveIn] using hx, rfl⟩)
    simpa [Flat.Frame.ofList] using this.symm

/-- Two Lin states related up to dead locations are related after the same call of an import, when
the import returns the callee's number of words and reads only the argument words of the locations
live at its entry. -/
theorem imp_flex {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets}
    (hck : ∀ lv, lvo = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true)
    {s u : Lin.State} (hR : RegAlloc.Live.R P lvo s u) {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn)
    {g d : Nat} {args : List Flat.Operand} (hi : fn.code[s.pc]? = some (.call g args d))
    {im : Imp} (hrd : im.ReadsLive lvo g) (oracle : Oracle)
    (hlen : (im.mean oracle (args.map (Flat.Operand.eval u.frame)) u.mem u.world).rets.length =
      RegAlloc.retLen P g) :
    RegAlloc.Live.R P lvo (im.exec oracle args d s) (im.exec oracle args d u) := by
  have hv := args_flex hck hR hf hi
  cases lvo with
  | none =>
    simp only [RegAlloc.Live.R] at hR
    subst hR
    rfl
  | some lv =>
    simp only [RegAlloc.Live.R] at hR ⊢
    have hc := RegAlloc.checked_of (hck lv rfl)
    obtain ⟨fn', hf', hok⟩ := hc.fn s.fn fn hf
    rw [hf] at hf'; cases hf'
    obtain ⟨-, -, -, hk⟩ := RegAlloc.fnOk_spec hok
    obtain ⟨ins', hi', hins⟩ := hk s.pc _ hi
    rw [hi] at hi'; cases hi'
    simp only [RegAlloc.instrOk, Bool.and_eq_true, beq_iff_eq] at hins
    have hA := hR.frame
    obtain ⟨hm, hc', -⟩ := hrd oracle _ _ hv s.mem s.world
    have hfn := hR.fn; have hpc := hR.pc; have hmem := hR.mem; have hw := hR.world
    have hclk := hR.clock
    refine ⟨hfn, by simp [Imp.exec, hpc], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Imp.exec, hmem, hw, hm]
    · simp only [Imp.exec, hmem, hw, hm]
    · simp only [Imp.exec, hmem, hw, hc', hclk]
    · rw [hmem, hw, ← hm] at hlen
      simp only [Imp.exec, hmem, hw, ← hm]
      exact RegAlloc.resOk_agree hA hins.2 _ hlen
    · exact hR.stack
    · simp only [Imp.exec, hR.blocks]

/-- Two Lin states related up to dead locations have the same memory and clock. -/
theorem R_mem {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets} {s u : Lin.State}
    (hR : RegAlloc.Live.R P lvo s u) : u.mem = s.mem ∧ u.clock = s.clock := by
  cases lvo with
  | none => simp only [RegAlloc.Live.R] at hR; subst hR; exact ⟨rfl, rfl⟩
  | some lv => exact ⟨hR.mem, hR.clock⟩

/-- Two Lin states related up to dead locations have the same block state. -/
theorem R_blocks {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets} {s u : Lin.State}
    (hR : RegAlloc.Live.R P lvo s u) : u.blocks = s.blocks := by
  cases lvo with
  | none => simp only [RegAlloc.Live.R] at hR; subst hR; rfl
  | some lv => exact hR.blocks

/-- Two Lin states related up to dead locations have the same stack depth. -/
theorem depth_flex {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets} {s u : Lin.State}
    (hR : RegAlloc.Live.R P lvo s u) (frameModel : FrameModel) : u.depth frameModel P = s.depth frameModel P := by
  cases lvo with
  | none => simp only [RegAlloc.Live.R] at hR; subst hR; rfl
  | some lv =>
    simp only [RegAlloc.Live.R] at hR
    have hst : ∀ (g : Nat) (st st' : List Lin.Act), RegAlloc.StackRel P (RegAlloc.idMaps lv) g st st' →
        st'.map (·.fn) = st.map (·.fn) := by
      intro g st
      induction st generalizing g with
      | nil => intro st' h; cases st' <;> simp_all [RegAlloc.StackRel]
      | cons a st ih =>
        intro st' h
        cases st' with
        | nil => exact h.elim
        | cons b st' => simp only [List.map_cons, h.1, ih a.fn st' h.2.2.2]
    have h := hst _ _ _ hR.stack
    unfold Lin.State.depth
    rw [hR.fn]
    congr 1
    have e1 : u.stack.map (fun a => P.frameBytes frameModel a.fn) = (u.stack.map (·.fn)).map (P.frameBytes frameModel) := by
      simp [Function.comp_def]
    have e2 : s.stack.map (fun a => P.frameBytes frameModel a.fn) = (s.stack.map (·.fn)).map (P.frameBytes frameModel) := by
      simp [Function.comp_def]
    rw [e1, e2, h]

/-! ## Where an open run stops -/

/-- State `s` of program `P` is where an open run stops: its world has halted, or it is at `ret`
with no activation suspended. -/
def OFinal (P : Lin.Prog) (s : State) : Prop :=
  s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret

/-- A running state at `ret` with nothing suspended takes no step of the open semantics. -/
theorem ostep_ret {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s : State} {fn : Lin.Fn} (hw : s.world.halted = false) (hst : s.stack = [])
    (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some .ret) :
    ostep costModel P I oracle s = none := by
  have himp : impAt P I s = none := by simp [impAt, hf, hi]
  simp only [ostep, hw, Bool.false_eq_true, ite_false, himp]
  rw [Lin.step_fetch hw hf hi rfl]
  simp [Lin.exec, hst]

/-- A halted state stays where it is for any number of steps of the open semantics. -/
theorem orun_halted {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s : State} (hh : s.world.halted = true) : ∀ n, (osem costModel P I).run oracle s n = some s
  | 0 => rfl
  | n + 1 => by
    rw [Sem.run_succ]
    have : ostep costModel P I oracle s = some s := by simp [ostep, hh]
    simp only [this, Option.bind_some]
    exact orun_halted hh n

/-- From a state where an open run stops, a further run reaches only that state. -/
theorem orun_from_final {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s t : State} (hs : OFinal P s) {n : Nat} (h : (osem costModel P I).run oracle s n = some t) : t = s := by
  rcases hs with hh | ⟨fn, hst, hf, hi⟩
  · rw [orun_halted hh n] at h; cases h; rfl
  · cases n with
    | zero => cases h; rfl
    | succ n =>
      by_cases hh : s.world.halted = true
      · rw [orun_halted hh] at h; cases h; rfl
      · rw [Sem.run_succ] at h
        have : ostep costModel P I oracle s = none := ostep_ret (Bool.eq_false_iff.2 hh) hst hf hi
        change (ostep costModel P I oracle s).bind _ = _ at h
        rw [this] at h; cases h

/-- Two runs of the open semantics from one state that both reach a state where a run stops reach
the same state, because the semantics is deterministic and nothing steps on from such a state. -/
theorem ofinal_unique {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {x s t : State} {n m : Nat} (hn : (osem costModel P I).run oracle x n = some s) (hs : OFinal P s)
    (hm : (osem costModel P I).run oracle x m = some t) (ht : OFinal P t) : t = s := by
  rcases Nat.le_total n m with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Sem.run_add_of hn] at hm
    exact orun_from_final hs hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Sem.run_add_of hm] at hn
    exact (orun_from_final ht hn).symm

/-- Two ends of one open call agree: the same memory, world and clock, and, when the world is
running, the same returned words. Both runs reach a state where the run stops, which is one state
(`ofinal_unique`). -/
theorem oreturns_unique {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {b : Blocks} {o o' : Outcome} {clk clk' : Nat}
    (h1 : OReturns costModel P I oracle g f h w b o clk) (h2 : OReturns costModel P I oracle g f h w b o' clk') :
    o'.bytes = o.bytes ∧ o'.world = o.world ∧ clk' = clk ∧ (o.world.halted = false → o'.rets = o.rets) := by
  obtain ⟨n, s, hn, hc, hm, hw, he⟩ := h1
  obtain ⟨n', t, hn', hc', hm', hw', he'⟩ := h2
  have hs : OFinal P s := he.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  have ht : OFinal P t := he'.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  obtain rfl := ofinal_unique hn hs hn' ht
  refine ⟨hm'.symm.trans hm, hw'.symm.trans hw, hc'.symm.trans hc, fun hr => ?_⟩
  -- a running end is at `ret`, whose operands give the words
  rcases he with hh | ⟨fn, -, hf, -, ho⟩
  · rw [hw, hr] at hh; cases hh
  rcases he' with hh | ⟨fn', -, hf', -, ho'⟩
  · rw [hw, hr] at hh; cases hh
  rw [hf] at hf'; cases hf'; rw [ho, ho']

/-! ## Runs up to dead locations -/

/-- Two states of the open semantics of `P` agree on every location live under the live sets
`lf`, or have both halted with one world, memory, clock and block state. -/
def ORel (P : Lin.Prog) (lf : RegAlloc.LiveFn) (s u : State) : Prop :=
  RegAlloc.Live.R P (lf.live P) s u ∨
    (s.world.halted = true ∧ u.world = s.world ∧ u.mem = s.mem ∧ u.clock = s.clock ∧ u.blocks = s.blocks)

/-- Each import of `I` reads only the argument words of the locations live at its entry under the
live sets `lf`, and on an entry that meets its precondition and whose world does not halt, it
returns as many words as function `g` of `P` returns (proof-only). A module's view gives each
import a stub that returns the words of the import's signature. -/
def ImpsFlex (P : Lin.Prog) (lf : RegAlloc.LiveFn) (I : List Imp) : Prop :=
  ∀ g im, I[g]? = some im → im.ReadsLive (lf.live P) g ∧
    ∀ oracle vs h w, w.halted = false → im.pre oracle vs h w → (im.mean oracle vs h w).world.halted = false →
      (im.mean oracle vs h w).rets.length = RegAlloc.retLen P g

/-- The import called at a state depends only on its function and position. -/
theorem impAt_congr {P : Lin.Prog} {I : List Imp} {s u : State} (hf : u.fn = s.fn)
    (hp : u.pc = s.pc) : impAt P I u = impAt P I s := by
  simp only [impAt, hf, hp]

/-- One step of the open semantics from states related by `ORel` is matched by one step to
related states, when a call of an import at the first state meets the import's precondition. -/
theorem ostep_flex {costModel : CostModel} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    (hI : ImpsFlex P lf I) {oracle : Oracle} {s u s' : State} (hR : ORel P lf s u)
    (hpre : ∀ im args d, s.world.halted = false → impAt P I s = some (im, args, d) →
      im.pre oracle (args.map (Operand.eval s.frame)) s.mem s.world)
    (hs : ostep costModel P I oracle s = some s') : ∃ u', ostep costModel P I oracle u = some u' ∧ ORel P lf s' u' := by
  rcases hR with hR | ⟨hh, hw, hm, hc, hb⟩
  · obtain ⟨hfu, hpcu, hwu⟩ := (RegAlloc.Live.flex P lf).same hR
    by_cases hh : s.world.halted = true
    · have e : s' = s := by simp only [ostep, hh, ite_true, Option.some.injEq] at hs; exact hs.symm
      subst e
      exact ⟨u, by simp [ostep, hwu, hh], .inl hR⟩
    have hw : s.world.halted = false := Bool.eq_false_iff.2 hh
    have hwu' : u.world.halted = false := by rw [hwu]; exact hw
    have hia := impAt_congr (P := P) (I := I) hfu hpcu
    cases himp : impAt P I s with
    | some x =>
      obtain ⟨im, args, d⟩ := x
      simp only [ostep, hw, Bool.false_eq_true, ite_false, himp, Option.some.injEq] at hs
      subst hs
      refine ⟨im.exec oracle args d u, by simp [ostep, hwu', hia, himp], ?_⟩
      obtain ⟨fn, g, hf, hi, hI'⟩ := impAt_eq_some.1 himp
      have hck : ∀ lv, lf.live P = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true :=
        fun lv h => lf.ok P lv h
      obtain ⟨hrd, hlen⟩ := hI g im hI'
      have hv := args_flex hck hR hf hi
      obtain ⟨humem, -⟩ := R_mem hR
      obtain ⟨hmean, hcost, -⟩ := hrd oracle _ _ hv s.mem s.world
      by_cases hho : (im.mean oracle (args.map (Operand.eval s.frame)) s.mem s.world).world.halted = true
      · refine .inr ⟨hho, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Imp.exec, humem, hwu, hmean, hcost, (R_mem hR).2, R_blocks hR]
      · refine .inl (imp_flex hck hR hf hi hrd oracle ?_)
        rw [humem, hwu, ← hmean]
        exact hlen oracle _ s.mem s.world hw (hpre im args d hw himp) (Bool.eq_false_iff.2 hho)
    | none =>
      simp only [ostep, hw, Bool.false_eq_true, ite_false, himp] at hs
      obtain ⟨u', hu', hR'⟩ := (RegAlloc.Live.flex P lf).step hR hs
      exact ⟨u', by simp only [ostep, hwu', Bool.false_eq_true, ite_false, hia, himp]; exact hu', .inl hR'⟩
  · have e : s' = s := by simp only [ostep, hh, ite_true, Option.some.injEq] at hs; exact hs.symm
    subst e
    exact ⟨u, by simp [ostep, hw, hh], .inr ⟨hh, hw, hm, hc, hb⟩⟩

/-- A run of the open semantics from states related by `ORel` is matched by a run of the same
length to related states, when every call of an import that the first run makes meets the
import's precondition. -/
theorem orun_flex {costModel : CostModel} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    (hI : ImpsFlex P lf I) {oracle : Oracle} :
    ∀ (n : Nat) {s u s' : State}, ORel P lf s u → CallsMeet costModel P I oracle s →
      (osem costModel P I).run oracle s n = some s' →
      ∃ u', (osem costModel P I).run oracle u n = some u' ∧ ORel P lf s' u'
  | 0, _, u, _, hR, _, h => by cases h; exact ⟨u, rfl, hR⟩
  | n + 1, s, u, s', hR, hC, h => by
    rw [Sem.run_succ] at h ⊢
    cases hs : ostep costModel P I oracle s with
    | none => change (ostep costModel P I oracle s).bind _ = _ at h; rw [hs] at h; cases h
    | some s₁ =>
      change (ostep costModel P I oracle s).bind _ = _ at h
      rw [hs, Option.bind_some] at h
      obtain ⟨u₁, hu₁, hR₁⟩ := ostep_flex hI hR (fun im args d hw hi => hC 0 s im args d rfl hw hi) hs
      have hu₁' : (osem costModel P I).step oracle u = some u₁ := hu₁
      rw [hu₁', Option.bind_some]
      exact orun_flex hI n hR₁ (hC.step hs) h

/-- A state related by `ORel` to a state where an open run stops is one too. -/
theorem ORel.final {P : Lin.Prog} {lf : RegAlloc.LiveFn} {s u : State} (hR : ORel P lf s u)
    (hs : OFinal P s) : OFinal P u := by
  rcases hR with hR | ⟨hh, hw, -, -⟩
  · obtain ⟨hfu, hpcu, hwu⟩ := (RegAlloc.Live.flex P lf).same hR
    rcases hs with hh | ⟨fn, hst, hf, hi⟩
    · exact .inl (by rw [hwu]; exact hh)
    · refine .inr ⟨fn, ?_, by rw [hfu]; exact hf, by rw [hpcu]; exact hi⟩
      cases h : lf.live P with
      | none => simp only [h, RegAlloc.Live.R] at hR; subst hR; exact hst
      | some lv =>
        have hS := (show RegAlloc.Rel P (RegAlloc.idMaps lv) s u by
          simpa [RegAlloc.Live.flex, h, RegAlloc.Live.R] using hR).stack
        rw [hst] at hS
        cases hu : u.stack with
        | nil => rfl
        | cons a st => rw [hu] at hS; exact hS.elim
  · exact .inl (by rw [hw]; exact hh)

/-- The entry states of one function whose frames agree on the locations live at its entry are
related by `ORel`. -/
theorem orel_entry {P : Lin.Prog} {lf : RegAlloc.LiveFn} {lv : RegAlloc.LiveSets}
    (hlv : lf.live P = some lv) {g : Nat} {f f' : Frame}
    (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) (h : Heap) (w : World) (b : Blocks) :
    ORel P lf (linEntry g f h w b) (linEntry g f' h w b) := by
  refine .inl ?_
  rw [hlv]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, trivial, rfl⟩
  rw [RegAlloc.mapOf_idMaps]
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact (hag x hx).symm

/-- The open calls of function `g` from two frames that agree on the locations live at `g`'s
entry end alike, when each import reads only its live argument words and returns its stub's
number of words. The two calls end with the same clock, memory and world, and, when they do not
halt, with the same returned words, when every call of an import that the first makes meets the
import's precondition. -/
theorem oreturns_flex {costModel : CostModel} {P : Lin.Prog} {I : List Imp}
    {lf : RegAlloc.LiveFn} {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv)
    (hI : ImpsFlex P lf I) {oracle : Oracle} {g : Nat} {f f' : Frame}
    (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Heap} {w : World} {b : Blocks} {o o' : Outcome}
    {clk clk' : Nat} (h1 : OReturns costModel P I oracle g f h w b o clk)
    (hC : CallsMeet costModel P I oracle (linEntry g f h w b))
    (h2 : OReturns costModel P I oracle g f' h w b o' clk') :
    clk' = clk ∧ o'.bytes = o.bytes ∧ o'.world = o.world ∧
      (o.world.halted = false → o'.rets = o.rets) := by
  obtain ⟨n, s, hr, hclk, hmem, hwo, hend⟩ := h1
  obtain ⟨m, t, hr', hclk', hmem', hwo', hend'⟩ := h2
  have hfs : OFinal P s := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  obtain ⟨u, hu, hR⟩ := orun_flex hI n (orel_entry hlv hag h w b) hC hr
  have hft : OFinal P t := hend'.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  have htu : t = u := ofinal_unique hu (hR.final hfs) hr' hft
  subst htu
  have hRw : t.world = s.world ∧ t.mem = s.mem ∧ t.clock = s.clock := by
    rcases hR with hR | ⟨-, hw, hm, hc, -⟩
    · obtain ⟨-, -, hwu⟩ := (RegAlloc.Live.flex P lf).same hR
      exact ⟨hwu, (R_mem hR).1, (R_mem hR).2⟩
    · exact ⟨hw, hm, hc⟩
  refine ⟨by rw [← hclk, ← hclk', hRw.2.2], by rw [← hmem, ← hmem', hRw.2.1],
    by rw [← hwo, ← hwo', hRw.1], fun hno => ?_⟩
  have hsn : s.world.halted = false := by rw [hwo]; exact hno
  have htn : t.world.halted = false := by rw [hRw.1]; exact hsn
  obtain ⟨fn, -, hf, hi, hrets⟩ := hend.resolve_left (by rw [hsn]; simp)
  obtain ⟨fn', -, hf', -, hrets'⟩ := hend'.resolve_left (by rw [htn]; simp)
  have hR' : RegAlloc.Live.R P (lf.live P) s t := hR.resolve_right fun ⟨hh, _⟩ => by
    rw [hsn] at hh; cases hh
  obtain ⟨hfu, hpcu, -⟩ := (RegAlloc.Live.flex P lf).same hR'
  rw [hfu, hf] at hf'; cases hf'
  rw [hrets, hrets']
  rw [hlv] at hR'
  have hc := RegAlloc.checked_of (lf.ok P lv hlv)
  obtain ⟨fn₂, hf₂, hok⟩ := hc.fn s.fn fn hf
  rw [hf] at hf₂; cases hf₂
  obtain ⟨-, -, -, hk⟩ := RegAlloc.fnOk_spec hok
  obtain ⟨ins', hi', hins⟩ := hk s.pc _ hi
  rw [hi] at hi'; cases hi'
  simp only [RegAlloc.instrOk] at hins
  exact RegAlloc.opsOk_eval hR'.frame hins

/-- The calls of imports that a run makes from a state related by `ORel` to the start of a run
that stops meet the imports' preconditions when the calls of the run that stops do. Up to the
stop the two runs stay related, and related states call one import with the same live argument
words, memory and world; after the stop the second run stays where it stopped. -/
theorem callsMeet_flex {costModel : CostModel} {P : Lin.Prog} {I : List Imp}
    {lf : RegAlloc.LiveFn} (hI : ImpsFlex P lf I) {oracle : Oracle} {s u e : State} {n : Nat}
    (hR : ORel P lf s u) (hC : CallsMeet costModel P I oracle s) (hn : (osem costModel P I).run oracle s n = some e)
    (he : OFinal P e) : CallsMeet costModel P I oracle u := by
  have hck : ∀ lv, lf.live P = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true :=
    fun lv h => lf.ok P lv h
  -- the calls of the second run up to the stop are calls of related states
  have hle : ∀ m y im args d, m ≤ n → (osem costModel P I).run oracle u m = some y → y.world.halted = false →
      impAt P I y = some (im, args, d) → im.pre oracle (args.map (Operand.eval y.frame)) y.mem y.world := by
    intro m y im args d hm hy hyw hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := osem costModel P I) hm (by rw [hn]; rfl))
    obtain ⟨y', hy', hRxy⟩ := orun_flex hI m hR hC hx
    rw [hy] at hy'; cases hy'
    rcases hRxy with hRxy | ⟨hh, hw, -, -⟩
    · obtain ⟨hfu, hpcu, hwu⟩ := (RegAlloc.Live.flex P lf).same hRxy
      have hix : impAt P I x = some (im, args, d) := by rw [← impAt_congr hfu hpcu]; exact hi
      obtain ⟨fn, g, hf, hc, hI'⟩ := impAt_eq_some.1 hix
      have hxw : x.world.halted = false := by rw [← hwu]; exact hyw
      have hp := hC m x im args d hx hxw hix
      obtain ⟨hmem, -⟩ := R_mem hRxy
      rw [hmem, hwu, ← ((hI g im hI').1 oracle _ _ (args_flex hck hRxy hf hc) x.mem x.world).2.2]
      exact hp
    · rw [hw, hh] at hyw; cases hyw
  intro m y im args d hy hyw hi
  rcases Nat.le_total m n with hm | hm
  · exact hle m y im args d hm hy hyw hi
  · -- after the stop the second run stays at its state at the stop
    obtain ⟨y', hy', hRe⟩ := orun_flex hI n hR hC hn
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Sem.run_add_of hy'] at hy
    rw [orun_from_final (hRe.final he) hy] at hyw hi ⊢
    exact hle n y' im args d (Nat.le_refl _) hy' hyw hi

/-! ## The function that returns -/

/-- The activations `st` under a running function `f` come down to `root` at the bottom: `f` is
`root` when nothing is suspended, and otherwise the bottom activation's chain does. -/
def Bottom (root : Nat) : Nat → List Act → Prop
  | f, [] => f = root
  | _, a :: st => Bottom root a.fn st

/-- A step of the open semantics keeps the function at the bottom of the activations. -/
theorem ostep_bottom {costModel : CostModel} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    {root : Nat} {s s' : State} (h : ostep costModel P I oracle s = some s')
    (hb : Bottom root s.fn s.stack) : Bottom root s'.fn s'.stack := by
  unfold ostep at h
  split at h
  · cases h; exact hb
  · split at h
    · cases h; exact hb
    · unfold Lin.step at h
      split at h
      · cases h; exact hb
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · rename_i i _ _
              cases i <;> simp only [Lin.exec, Option.some.injEq] at h
              case call => subst h; exact hb
              case ret =>
                split at h
                · cases h
                · rename_i a st hst
                  cases h
                  rw [hst] at hb
                  exact hb
              all_goals (subst h; exact hb)
            · cases h

/-- A state of an open run from the entry of `g` with nothing suspended runs `g`. -/
theorem orun_root {costModel : CostModel} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {b : Blocks} {n : Nat} {s : State}
    (hr : (osem costModel P I).run oracle (linEntry g f h w b) n = some s) (hst : s.stack = []) : s.fn = g := by
  suffices ∀ n (x s : State), Bottom g x.fn x.stack → (osem costModel P I).run oracle x n = some s →
      Bottom g s.fn s.stack by
    have := this n (linEntry g f h w b) s (show Bottom g g [] from rfl) hr
    rw [hst] at this; exact this
  intro n
  induction n with
  | zero => intro x s hb h; cases h; exact hb
  | succ n ih =>
    intro x s hb h
    rw [Sem.run_succ] at h
    cases hs : ostep costModel P I oracle x with
    | none => change (ostep costModel P I oracle x).bind _ = _ at h; rw [hs] at h; cases h
    | some x₁ =>
      change (ostep costModel P I oracle x).bind _ = _ at h
      rw [hs, Option.bind_some] at h
      exact ih x₁ s (ostep_bottom hs hb) h

/-! ## Runs from memories that agree on the bytes they read

An open run whose every load, extern input and byte lent to an import is a byte of a set `W` or a
byte that the run wrote earlier does not depend on the other bytes of memory, when each import reads
only the bytes lent to it (`Imp.OnLent`). `ostep_agree` proves this for one step and `orun_agree`
for a run, with the bytes written so far added to the bytes the two memories agree on. A step's
written bytes are those of a store, of the block of an own function's call, which the stack oracle
fills, of an extern's output and the bytes an import owns. `oreturns_agree` gives the open call from
a memory that agrees on `W` the clock, returned words and world of the call from the first memory.

An open run from an entry whose blocks are its root and the blocks its caller lends reads, at each
state whose calls of imports lend bytes in its blocks, only bytes of those blocks or bytes it wrote
earlier (`readsIn_lent`). A step reads only bytes of reachable blocks, because Lin gets stuck on any
other access (`stepReads_reach`), and each block the run reaches is the root, a lent block or a
callee's block, which the stack oracle wrote whole when the call placed it (`ostep_live`). -/

/-- A byte lies in the `n` bytes from `a` when it is `a` plus a number below `n`. -/
theorem inRange_iff {a y : UInt64} {n : Nat} :
    Memory.InRange a n y ↔ ∃ i, i < n ∧ y = a + UInt64.ofNat i := by
  unfold Memory.InRange
  constructor
  · intro h; exact ⟨_, h, by rw [UInt64.ofNat_toNat]; grind⟩
  · rintro ⟨i, hi, rfl⟩
    have : (a + UInt64.ofNat i - a).toNat = i % 2 ^ 64 := by
      grind
    omega

/-- The fold of a load reads only the bytes at the offsets it folds over. -/
theorem foldr_load_congr {h h' : Heap} {a : UInt64} : ∀ (l : List Nat),
    (∀ i ∈ l, h (a + UInt64.ofNat i) = h' (a + UInt64.ofNat i)) →
    l.foldr (fun (i : Nat) (acc : UInt64) => (acc <<< 8) ||| (h (a + UInt64.ofNat i)).toUInt64) 0 =
      l.foldr (fun (i : Nat) (acc : UInt64) => (acc <<< 8) ||| (h' (a + UInt64.ofNat i)).toUInt64) 0
  | [], _ => rfl
  | i :: l, hl => by
    simp only [List.foldr_cons, hl i List.mem_cons_self,
      foldr_load_congr l (fun j hj => hl j (List.mem_cons_of_mem _ hj))]

/-- A load from two memories that agree on the bytes it covers gives one word. -/
theorem load_agree {h h' : Heap} (w : Flat.Width) (a : UInt64)
    (hag : ∀ y, Memory.InRange a w.bytes y → h y = h' y) : h.load w a = h'.load w a := by
  cases w
  · have := hag a (inRange_iff.2 ⟨0, by simp [Flat.Width.bytes], by simp⟩)
    simp [Flat.Heap.load, this]
  · simp only [Flat.Heap.load]
    exact foldr_load_congr _ fun i hi => hag _ (inRange_iff.2 ⟨i, by simpa [Flat.Width.bytes] using hi, rfl⟩)

/-- A fold of byte stores from two memories leaves them agreeing at a byte where they agreed or
that one of the stores writes. -/
theorem foldl_store_agree {a : UInt64} (v : UInt64) {y : UInt64} : ∀ (l : List Nat) (h h' : Heap),
    (h y = h' y ∨ ∃ i ∈ l, y = a + UInt64.ofNat i) →
    l.foldl (fun h i => h.store8 (a + UInt64.ofNat i) (v >>> (8 * UInt64.ofNat i)).toUInt8) h y =
      l.foldl (fun h i => h.store8 (a + UInt64.ofNat i) (v >>> (8 * UInt64.ofNat i)).toUInt8) h' y
  | [], h, h', hy => by
    rcases hy with hy | ⟨i, hi, -⟩
    · exact hy
    · cases hi
  | i :: l, h, h', hy => by
    simp only [List.foldl_cons]
    apply foldl_store_agree v l
    by_cases he : y = a + UInt64.ofNat i
    · left; simp [Flat.Heap.store8, he]
    · rcases hy with hy | ⟨j, hj, rfl⟩
      · left; simp [Flat.Heap.store8, he, hy]
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd rfl he
        · exact .inr ⟨j, hj, rfl⟩

/-- A store into two memories leaves them agreeing at a byte where they agreed or that the store
covers. -/
theorem store_agree {h h' : Heap} (w : Flat.Width) (a v y : UInt64)
    (hy : h y = h' y ∨ Memory.InRange a w.bytes y) : h.store w a v y = h'.store w a v y := by
  cases w
  · simp only [Flat.Heap.store, Flat.Heap.store8]
    by_cases he : y = a
    · simp [he]
    · rcases hy with hy | hy
      · simp [he, hy]
      · obtain ⟨i, hi, rfl⟩ := inRange_iff.1 hy
        have : i = 0 := by simpa [Flat.Width.bytes] using hi
        subst this; simp at he
  · simp only [Flat.Heap.store]
    apply foldl_store_agree
    rcases hy with hy | hy
    · exact .inl hy
    · obtain ⟨i, hi, rfl⟩ := inRange_iff.1 hy
      exact .inr ⟨i, List.mem_range.2 (by simpa [Flat.Width.bytes] using hi), rfl⟩

/-- Writing bytes into two memories leaves them agreeing at a byte where they agreed or that is
written. -/
theorem writeBytes_agree {y : UInt64} : ∀ (bs : List UInt8) (h h' : Heap) (a : UInt64),
    (h y = h' y ∨ ∃ i, i < bs.length ∧ y = a + UInt64.ofNat i) →
    Flat.Heap.writeBytes h a bs y = Flat.Heap.writeBytes h' a bs y
  | [], h, h', a, hy => by
    rcases hy with hy | ⟨i, hi, -⟩
    · exact hy
    · cases hi
  | b :: bs, h, h', a, hy => by
    simp only [Flat.Heap.writeBytes]
    apply writeBytes_agree bs
    by_cases he : y = a
    · left; simp [Flat.Heap.store8, he]
    · rcases hy with hy | ⟨i, hi, rfl⟩
      · left; simp [Flat.Heap.store8, he, hy]
      · cases i with
        | zero => simp at he
        | succ i =>
          refine .inr ⟨i, by simpa using hi, ?_⟩
          rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat i)]
          rfl

/-- The bytes that the input buffers in memory of an extern call with arguments `args` read, in
frame `f`. -/
def extReads (f : Frame) : List Flat.ExtArg → UInt64 → Prop
  | [] => fun _ => False
  | .mem a n :: as => fun y => Memory.InRange (a.eval f) (n.eval f).toNat y ∨ extReads f as y
  | _ :: as => extReads f as

/-- The bytes that an extern call writes, in frame `f`, memory `h` and world `w`: the bytes the
oracle's reply supplies for its output buffer in memory, or the eight bytes of its second-word
destination. -/
def extWrites (oracle : Oracle) (sym : String) (nr : Bool) (args : List Flat.ExtArg) (f : Frame)
    (h : Heap) (w : World) : UInt64 → Prop :=
  let c : Call := ⟨sym, Flat.extWords f args, Flat.extBytes h f args, Flat.extCaps f args⟩
  match Flat.extOutArg args with
  | none =>
    match Flat.extHiArg args with
    | none => fun _ => False
    | some a => Memory.InRange (a.eval f) 8
  | some (a, _) =>
    Memory.InRange (a.eval f) ((fitOut c.outCaps (w.ask oracle c nr).1.bytesOut).headD []).length

/-- The input buffers of an extern call from two memories that agree on the bytes they read hold
the same bytes. -/
theorem extBytes_agree {f : Frame} {h h' : Heap} : ∀ (args : List Flat.ExtArg),
    (∀ y, extReads f args y → h y = h' y) → Flat.extBytes h f args = Flat.extBytes h' f args
  | [], _ => rfl
  | .mem a n :: as, hr => by
    simp only [Flat.extBytes, Flat.Heap.read, List.cons.injEq]
    refine ⟨List.map_congr_left fun i hi => hr _ (.inl (inRange_iff.2 ⟨i, List.mem_range.1 hi, rfl⟩)),
      extBytes_agree as fun y hy => hr y (.inr hy)⟩
  | .word _ :: as, hr => by simpa [Flat.extBytes] using extBytes_agree as hr
  | .bytes _ :: as, hr => by simpa [Flat.extBytes] using extBytes_agree as hr
  | .out _ :: as, hr => by simpa [Flat.extBytes] using extBytes_agree as hr
  | .outMem _ _ :: as, hr => by simpa [Flat.extBytes] using extBytes_agree as hr
  | .wordOut _ :: as, hr => by simpa [Flat.extBytes] using extBytes_agree as hr

/-- An extern call from two memories that agree on the bytes its input buffers read and on the
bytes `A` delivers the same word and world, and leaves memories that agree on `A` and on the bytes
it writes. -/
theorem extRun_agree (oracle : Oracle) (sym : String) (nr : Bool) (args : List Flat.ExtArg)
    (f : Frame) {h h' : Heap} (w : World) {A : UInt64 → Prop} (hA : ∀ y, A y → h y = h' y)
    (hr : ∀ y, extReads f args y → h y = h' y) :
    (Flat.extRun oracle sym nr args f h' w).1 = (Flat.extRun oracle sym nr args f h w).1 ∧
    (Flat.extRun oracle sym nr args f h' w).2.2 = (Flat.extRun oracle sym nr args f h w).2.2 ∧
    ∀ y, A y ∨ extWrites oracle sym nr args f h w y →
      (Flat.extRun oracle sym nr args f h w).2.1 y = (Flat.extRun oracle sym nr args f h' w).2.1 y := by
  have hb := extBytes_agree args hr
  cases ho : Flat.extOutArg args with
  | none =>
    cases hh : Flat.extHiArg args with
    | none =>
      simp only [Flat.extRun, extWrites, hb, ho, hh, or_false]
      exact ⟨trivial, trivial, hA⟩
    | some a =>
      simp only [Flat.extRun, extWrites, hb, ho, hh]
      exact ⟨trivial, trivial, fun y hy => store_agree _ _ _ _ (hy.imp (hA y) id)⟩
  | some p =>
    obtain ⟨a, c⟩ := p
    simp only [Flat.extRun, extWrites, hb, ho]
    exact ⟨trivial, trivial, fun y hy => writeBytes_agree _ _ _ _ (hy.imp (hA y) inRange_iff.1)⟩

/-- The bytes that the step of program `V` at state `s` reads: those of a load, and those of the
input buffers in memory of an extern call, when the access lies in reachable blocks, because
otherwise the step gets stuck and reads nothing. -/
def stepReads (V : Lin.Prog) (s : State) : UInt64 → Prop :=
  match V.funs[s.fn]? with
  | none => fun _ => False
  | some fn =>
    match fn.code[s.pc]? with
    | some (.load w x a off) => fun y => (Instr.load w x a off).memOk s.blocks s.frame = true ∧
        Memory.InRange (a.eval s.frame + off) w.bytes y
    | some (.ext sym nr x args c) => fun y => (Instr.ext sym nr x args c).memOk s.blocks s.frame = true ∧
        extReads s.frame args y
    | _ => fun _ => False

/-- The bytes that the step of program `V` with the imports `I` at state `s` reads: those of its
own instruction (`stepReads`) and, at a call of an import, the bytes the call lends the import. -/
def stepReadsI (V : Lin.Prog) (I : ImpMap) (s : State) (y : UInt64) : Prop :=
  stepReads V s y ∨ ∃ im args d, impAt V I s = some (im, args, d) ∧ im.Lent (args.map (Operand.eval s.frame)) y

/-- The bytes that the step of program `V` with the imports `I` at state `s` writes with contents
that two memories agreeing on the bytes the step reads give alike: those of a store, the block of
an own function's call, which the stack oracle fills, the bytes an extern call writes and the bytes
a call of an import owns. -/
def stepWrites (V : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s : State) : UInt64 → Prop :=
  match V.funs[s.fn]? with
  | none => fun _ => False
  | some fn =>
    match fn.code[s.pc]? with
    | some (.store w a off _) => Memory.InRange (a.eval s.frame + off) w.bytes
    | some (.call g args _) =>
      match I g with
      | some im => im.Owned (args.map (Operand.eval s.frame))
      | none =>
        let own := (V.funs[g]?.map (·.data)).getD 0
        Memory.InRange (s.blocks.calleeBase own) own
    | some (.ext sym nr _ args _) => extWrites oracle sym nr args s.frame s.mem s.world
    | _ => fun _ => False

/-- Import `im` reads only the bytes a call lends it and writes only those it owns (proof-only).
From two memories that agree on the lent bytes its precondition holds alike, and on entries that
meet it its returned words, world and cost are alike and so are the owned bytes of its outcome,
which keeps every other byte of its entry. -/
def Imp.OnLent (im : Imp) : Prop :=
  ∀ oracle vs (h h' : Heap) w, (∀ y, im.Lent vs y → h y = h' y) →
    (im.pre oracle vs h w ↔ im.pre oracle vs h' w) ∧
    (∀ y, ¬ im.Owned vs y → (im.mean oracle vs h w).bytes y = h y) ∧
    (im.pre oracle vs h w → (im.mean oracle vs h' w).rets = (im.mean oracle vs h w).rets ∧
      (im.mean oracle vs h' w).world = (im.mean oracle vs h w).world ∧
      im.cost oracle vs h' w = im.cost oracle vs h w ∧
      ∀ y, im.Owned vs y → (im.mean oracle vs h' w).bytes y = (im.mean oracle vs h w).bytes y)

/-- Two results of steps or runs differ at most in memory, and their memories agree on the bytes
`A`: both are stuck, or both reach states that differ only in memory. -/
def MemAgree (A : UInt64 → Prop) : Option State → Option State → Prop
  | none, none => True
  | some t, some t' => t' = { t with mem := t'.mem } ∧ ∀ y, A y → t.mem y = t'.mem y
  | _, _ => False

/-- One step of the open semantics from two states that differ only in memory, whose memories
agree on the bytes `A` and on the bytes the step reads, reaches states that differ only in memory
and agree on `A` and on the bytes the step writes, when each import reads only the bytes lent to it
and a call of an import meets its precondition. -/
theorem ostep_agree {cm : CostModel} {V : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    (hI : ∀ g im, I g = some im → im.OnLent) {A : UInt64 → Prop} {s : State} {m : Heap}
    (hA : ∀ y, A y → s.mem y = m y)
    (hrd : s.world.halted = false → ∀ y, stepReadsI V I s y → s.mem y = m y)
    (hpre : ∀ im args d, s.world.halted = false → impAt V I s = some (im, args, d) →
      im.pre oracle (args.map (Operand.eval s.frame)) s.mem s.world) :
    MemAgree (fun y => A y ∨ (s.world.halted = false ∧ stepWrites V I oracle s y))
      (ostep cm V I oracle s) (ostep cm V I oracle { s with mem := m }) := by
  by_cases hh : s.world.halted = true
  · simp only [ostep, hh, ↓reduceIte, MemAgree]
    exact ⟨trivial, fun y hy => hy.elim (hA y) fun h => by cases h.1⟩
  have hw : s.world.halted = false := by simpa using hh
  have hia : impAt V I { s with mem := m } = impAt V I s := rfl
  cases himp : impAt V I s with
  | some x =>
    -- a call of an import: the outcomes agree on what the call returns and owns, and keep the rest
    obtain ⟨im, args, d⟩ := x
    obtain ⟨fn, g, hf, hc, hg⟩ := impAt_eq_some.1 himp
    have hL : ∀ y, im.Lent (args.map (Operand.eval s.frame)) y → s.mem y = m y :=
      fun y hy => hrd hw y (.inr ⟨im, args, d, himp, hy⟩)
    obtain ⟨-, hk, hrest⟩ := hI g im hg oracle (args.map (Operand.eval s.frame)) s.mem m s.world hL
    obtain ⟨hr, hwo, hco, hown⟩ := hrest (hpre im args d hw himp)
    have hk' := (hI g im hg oracle (args.map (Operand.eval s.frame)) m s.mem s.world
      fun y hy => (hL y hy).symm).2.1
    simp only [ostep, hw, Bool.false_eq_true, ↓reduceIte, hia, himp, MemAgree, Imp.exec]
    refine ⟨by simp only [hr, hwo, hco], fun y hy => ?_⟩
    by_cases ho : im.Owned (args.map (Operand.eval s.frame)) y
    · exact (hown y ho).symm
    · rw [hk y ho, hk' y ho]
      rcases hy with hy | ⟨-, hy⟩
      · exact hA y hy
      · simp only [stepWrites, hf, hc, hg] at hy; exact absurd hy ho
  | none =>
    -- every other step is Lin's, and each instruction is checked on its own
    cases hf : V.funs[s.fn]? with
    | none => simp [ostep, hw, hia, himp, Lin.step, hf, MemAgree]
    | some fn =>
      cases hc : fn.code[s.pc]? with
      | none => simp [ostep, hw, hia, himp, Lin.step, hf, hc, MemAgree]
      | some i =>
        by_cases hm' : i.memOk s.blocks s.frame = false
        · simp [ostep, hw, hia, himp, Lin.step, hf, hc, hm', MemAgree]
        have hm : i.memOk s.blocks s.frame = true := by simpa using hm'
        simp only [ostep, hw, Bool.false_eq_true, ↓reduceIte, hia, himp, Lin.step, hf, hc, hm]
        have hR : ∀ y, stepReads V s y → s.mem y = m y := fun y hy => hrd hw y (.inl hy)
        simp only [stepReads, hf, hc] at hR
        simp only [stepWrites, hf, hc]
        cases i
        case load w x a off =>
          simp only [Lin.exec, MemAgree, load_agree w _ fun y hy => hR y ⟨hm, hy⟩]
          exact ⟨by first | trivial | rfl, fun y hy => hy.elim (hA y) fun h => h.2.elim⟩
        case store w a off b =>
          simp only [Lin.exec, MemAgree]
          exact ⟨by first | trivial | rfl, fun y hy => store_agree _ _ _ _ (hy.imp (hA y) fun h => h.2)⟩
        case call g args d =>
          have hg : I g = none := by
            cases hg : I g with
            | none => rfl
            | some im => simp [impAt, hf, hc, hg] at himp
          simp only [Lin.exec, MemAgree, hg]
          refine ⟨by first | trivial | rfl, fun y hy => ?_⟩
          simp only [Millipede.Blocks.enterHeap, Millipede.Fill.initBlock]
          split
          · rfl
          · rcases hy with hy | ⟨-, hy⟩
            · exact hA y hy
            · exact absurd hy (by assumption)
        case ext sym nr x args c =>
          obtain ⟨h1, h2, h3⟩ := extRun_agree oracle sym nr args s.frame s.world hA fun y hy => hR y ⟨hm, hy⟩
          simp only [Lin.exec, MemAgree, h1, h2]
          exact ⟨by first | trivial | rfl, fun y hy => h3 y (hy.imp id fun h => h.2)⟩
        case ret =>
          simp only [Lin.exec]
          split <;> simp only [MemAgree] <;>
            exact ⟨by first | trivial | rfl, fun y hy => hy.elim (hA y) fun h => h.2.elim⟩
        all_goals
          simp only [Lin.exec, MemAgree]
          exact ⟨by first | trivial | rfl, fun y hy => hy.elim (hA y) fun h => h.2.elim⟩

/-- The bytes that the first `n` steps of the open run from `s₀` write in a running world. -/
def WrittenBy (cm : CostModel) (V : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₀ : State) (n : Nat)
    (y : UInt64) : Prop :=
  ∃ k x, k < n ∧ (osem cm V I).run oracle s₀ k = some x ∧ x.world.halted = false ∧
    stepWrites V I oracle x y

/-- Every byte that the open run from `s₀` reads in a running world lies in `W` or was written
earlier in the run (proof-only). A callee's block counts as written when the call places it,
because the stack oracle fills it. -/
def WrittenBeforeRead (cm : CostModel) (V : Lin.Prog) (I : ImpMap) (oracle : Oracle)
    (W : UInt64 → Prop) (s₀ : State) : Prop :=
  ∀ k x, (osem cm V I).run oracle s₀ k = some x → x.world.halted = false →
    ∀ y, stepReadsI V I x y → W y ∨ WrittenBy cm V I oracle s₀ k y

/-- A byte the first `n + 1` steps write is written by the first step or by the first `n` steps
of the run from the state the first step reaches. -/
theorem writtenBy_succ {cm : CostModel} {V : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s t : State}
    (ht : ostep cm V I oracle s = some t) {n : Nat} {y : UInt64}
    (hy : WrittenBy cm V I oracle s (n + 1) y) :
    (s.world.halted = false ∧ stepWrites V I oracle s y) ∨ WrittenBy cm V I oracle t n y := by
  obtain ⟨k, x, hk, hx, hw, hwr⟩ := hy
  cases k with
  | zero => cases hx; exact .inl ⟨hw, hwr⟩
  | succ k =>
    rw [Sem.run_succ] at hx
    change (ostep cm V I oracle s).bind _ = _ at hx
    rw [ht, Option.bind_some] at hx
    exact .inr ⟨k, x, by omega, hx, hw, hwr⟩

/-- Two open runs of `n` steps from states that differ only in memory, whose memories agree on
the bytes `A`, reach states that differ only in memory and agree on `A` and on every byte the run
wrote, when each import reads only the bytes lent to it, every byte the first run reads, the bytes
its calls lend included, lies in `A` or was written earlier, and each of its calls of an import meets the import's precondition. The proof is
`ostep_agree` at each step, with the bytes the step writes added to `A`. -/
theorem orun_agree {cm : CostModel} {V : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    (hI : ∀ g im, I g = some im → im.OnLent) :
    ∀ (n : Nat) (s : State) (m : Heap) (A : UInt64 → Prop), (∀ y, A y → s.mem y = m y) →
      (∀ k x, k < n → (osem cm V I).run oracle s k = some x → x.world.halted = false →
        ∀ y, stepReadsI V I x y → A y ∨ WrittenBy cm V I oracle s k y) →
      (∀ k x im args d, k < n → (osem cm V I).run oracle s k = some x → x.world.halted = false →
        impAt V I x = some (im, args, d) → im.pre oracle (args.map (Operand.eval x.frame)) x.mem x.world) →
      MemAgree (fun y => A y ∨ WrittenBy cm V I oracle s n y)
        ((osem cm V I).run oracle s n) ((osem cm V I).run oracle { s with mem := m } n)
  | 0, s, m, A, hA, _, _ => ⟨rfl, fun y hy => hy.elim (hA y) fun ⟨_, _, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, s, m, A, hA, hrd, hpre => by
    -- the first step keeps the agreement on `A` and the bytes it writes
    have h1 := ostep_agree (cm := cm) hI (A := A) hA
      (fun hw y hy => ((hrd 0 s (Nat.succ_pos _) rfl hw y hy).resolve_right
        fun ⟨_, _, hk, _⟩ => absurd hk (Nat.not_lt_zero _)) |> hA y)
      (fun im args d hw hi => hpre 0 s im args d (Nat.succ_pos _) rfl hw hi)
    simp only [Sem.run_succ]
    change MemAgree _ ((ostep cm V I oracle s).bind _) ((ostep cm V I oracle { s with mem := m }).bind _)
    cases ht : ostep cm V I oracle s with
    | none =>
      rw [ht] at h1
      cases ht' : ostep cm V I oracle { s with mem := m } with
      | none => trivial
      | some _ => rw [ht'] at h1; cases h1
    | some t =>
      rw [ht] at h1
      cases ht' : ostep cm V I oracle { s with mem := m } with
      | none => rw [ht'] at h1; cases h1
      | some t' =>
        rw [ht'] at h1
        obtain ⟨he, hag⟩ := h1
        simp only [Option.bind_some]
        rw [he]
        -- the rest of the run from the reached states, with the written bytes added to `A`
        have ih := orun_agree hI n t t'.mem _ hag
          (fun k x hk hx hw y hy => by
            have hx' : (osem cm V I).run oracle s (k + 1) = some x := by
              rw [Sem.run_succ]; change (ostep cm V I oracle s).bind _ = _; rw [ht]; exact hx
            rcases hrd (k + 1) x (by omega) hx' hw y hy with h | h
            · exact .inl (.inl h)
            · rcases writtenBy_succ ht h with h | h
              · exact .inl (.inr h)
              · exact .inr h)
          (fun k x im args d hk hx => hpre (k + 1) x im args d (by omega) (by
            rw [Sem.run_succ]; change (ostep cm V I oracle s).bind _ = _; rw [ht]; exact hx))
        revert ih
        cases (osem cm V I).run oracle t n <;> cases (osem cm V I).run oracle { t with mem := t'.mem } n <;>
          simp only [MemAgree, imp_self]
        rintro ⟨h1, h2⟩
        refine ⟨h1, fun y hy => h2 y ?_⟩
        rcases hy with hy | hy
        · exact .inl (.inl hy)
        · rcases writtenBy_succ ht hy with h | h
          · exact .inl (.inr h)
          · exact .inr h

section agree
variable {cm : CostModel} {V : Lin.Prog} {I : ImpMap} {oracle : Oracle}
  {W : UInt64 → Prop} {s₀ : State} {m : Heap}

/-- The open run from `s₀`, which reads only bytes in `W` or written earlier and whose calls of
imports meet their preconditions, and the run from a memory that agrees with `s₀`'s on `W`, reach
at each step states that differ only in memory and agree on `W` and on every byte written. -/
theorem orun_agree_of (hI : ∀ g im, I g = some im → im.OnLent) (hW : ∀ y, W y → s₀.mem y = m y)
    (hwbr : WrittenBeforeRead cm V I oracle W s₀) (hC : CallsMeet cm V I oracle s₀) (n : Nat) :
    MemAgree (fun y => W y ∨ WrittenBy cm V I oracle s₀ n y)
      ((osem cm V I).run oracle s₀ n) ((osem cm V I).run oracle { s₀ with mem := m } n) :=
  orun_agree hI n s₀ m W hW (fun k x _ hx hw y hy => hwbr k x hx hw y hy)
    (fun k x im args d _ hx hw hi => hC k x im args d hx hw hi)

/-- A state of the second run is the first run's state at the same step with another memory. -/
theorem run_agree_some (hI : ∀ g im, I g = some im → im.OnLent) (hW : ∀ y, W y → s₀.mem y = m y)
    (hwbr : WrittenBeforeRead cm V I oracle W s₀) (hC : CallsMeet cm V I oracle s₀) {n : Nat}
    {u : State} (hu : (osem cm V I).run oracle { s₀ with mem := m } n = some u) :
    ∃ x, (osem cm V I).run oracle s₀ n = some x ∧ u = { x with mem := u.mem } := by
  have h := orun_agree_of hI hW hwbr hC n
  rw [hu] at h
  revert h
  cases (osem cm V I).run oracle s₀ n with
  | none => simp [MemAgree]
  | some x => exact fun h => ⟨x, rfl, h.1⟩

/-- At each step the second run's state is the first's with a memory that agrees with the first's on
the bytes the first run's step reads. -/
theorem run_agree_reads (hI : ∀ g im, I g = some im → im.OnLent) (hW : ∀ y, W y → s₀.mem y = m y)
    (hwbr : WrittenBeforeRead cm V I oracle W s₀) (hC : CallsMeet cm V I oracle s₀) {n : Nat}
    {u : State} (hu : (osem cm V I).run oracle { s₀ with mem := m } n = some u) :
    ∃ x, (osem cm V I).run oracle s₀ n = some x ∧ u = { x with mem := u.mem } ∧
      (x.world.halted = false → ∀ y, stepReadsI V I x y → x.mem y = u.mem y) := by
  have h := orun_agree_of hI hW hwbr hC n
  rw [hu] at h
  revert h
  cases hx : (osem cm V I).run oracle s₀ n with
  | none => simp [MemAgree]
  | some x => exact fun h => ⟨x, rfl, h.1, fun hw y hy => h.2 y (hwbr n x hx hw y hy)⟩

/-- At each step the first run's state has a counterpart in the second run, the same state with
another memory. -/
theorem run_agree_fwd (hI : ∀ g im, I g = some im → im.OnLent) (hW : ∀ y, W y → s₀.mem y = m y)
    (hwbr : WrittenBeforeRead cm V I oracle W s₀) (hC : CallsMeet cm V I oracle s₀) {n : Nat}
    {x : State} (hx : (osem cm V I).run oracle s₀ n = some x) :
    ∃ u, (osem cm V I).run oracle { s₀ with mem := m } n = some u ∧ u = { x with mem := u.mem } := by
  have h := orun_agree_of hI hW hwbr hC n
  rw [hx] at h
  revert h
  cases (osem cm V I).run oracle { s₀ with mem := m } n with
  | none => simp [MemAgree]
  | some u => exact fun h => ⟨u, rfl, h.1⟩

/-- The calls of imports of the second run meet their preconditions, which read only the bytes lent
to the import, on which the two runs' memories agree. -/
theorem callsMeet_agree (hI : ∀ g im, I g = some im → im.OnLent) (hW : ∀ y, W y → s₀.mem y = m y)
    (hwbr : WrittenBeforeRead cm V I oracle W s₀) (hC : CallsMeet cm V I oracle s₀) :
    CallsMeet cm V I oracle { s₀ with mem := m } := by
  intro n u im args d hu hw hi
  obtain ⟨x, hx, hux, hrd⟩ := run_agree_reads hI hW hwbr hC hu
  have hi' : impAt V I x = some (im, args, d) := by rw [hux] at hi; exact hi
  have hw' : x.world.halted = false := by rw [hux] at hw; exact hw
  obtain ⟨-, g, -, -, hg⟩ := impAt_eq_some.1 hi'
  rw [congrArg State.frame hux, congrArg State.world hux]
  exact ((hI g im hg oracle _ x.mem u.mem x.world
    fun y hy => hrd hw' y (.inr ⟨im, args, d, hi', hy⟩)).1).1 (hC n x im args d hx hw' hi')

/-- The calls of imports of the second run lend bytes in its blocks, as the first run's do, because
the two runs' states differ only in memory. -/
theorem callsLend_agree (hI : ∀ g im, I g = some im → im.OnLent) (hW : ∀ y, W y → s₀.mem y = m y)
    (hwbr : WrittenBeforeRead cm V I oracle W s₀) (hC : CallsMeet cm V I oracle s₀)
    (hL : CallsLend cm V I oracle s₀) : CallsLend cm V I oracle { s₀ with mem := m } := by
  intro n u hu hw
  obtain ⟨x, hx, hux, -⟩ := run_agree_reads hI hW hwbr hC hu
  have hw' : x.world.halted = false := by rw [hux] at hw; exact hw
  rw [hux]; exact hL n x hx hw'

/-- The open call of function `g` from heap `h`, which reads only bytes in `W` or written earlier
and whose calls of imports meet their preconditions, ends from a heap that agrees with `h` on `W`
with the same clock, returned words and world, and with a memory that agrees on `W`. -/
theorem oreturns_agree (hI : ∀ g im, I g = some im → im.OnLent) {g : Nat} {f : Frame} {h h' : Heap}
    {w : World} {b : Blocks} {o : Outcome} {clk : Nat} (hW : ∀ y, W y → h y = h' y)
    (hwbr : WrittenBeforeRead cm V I oracle W (linEntry g f h w b))
    (hC : CallsMeet cm V I oracle (linEntry g f h w b)) (hr : OReturns cm V I oracle g f h w b o clk) :
    ∃ o₂ : Outcome, OReturns cm V I oracle g f h' w b o₂ clk ∧ o₂.rets = o.rets ∧ o₂.world = o.world ∧
      ∀ y, W y → o₂.bytes y = o.bytes y := by
  obtain ⟨n, s, hn, hc, hm, hw, he⟩ := hr
  have hx := orun_agree_of (m := h') hI hW hwbr hC n
  rw [hn] at hx
  revert hx
  cases ht : (osem cm V I).run oracle (linEntry g f h' w b) n with
  | none => intro hx; change MemAgree _ _ ((osem cm V I).run oracle (linEntry g f h' w b) n) at hx
            rw [ht] at hx; cases hx
  | some t =>
    intro hx
    change MemAgree _ _ ((osem cm V I).run oracle (linEntry g f h' w b) n) at hx
    rw [ht] at hx
    obtain ⟨he', hag⟩ := hx
    refine ⟨⟨o.rets, t.mem, o.world⟩, ⟨n, t, ht, ?_, rfl, ?_, ?_⟩, rfl, rfl,
      fun y hy => by rw [← hm]; exact (hag y (.inl hy)).symm⟩
    · rw [he']; exact hc
    · rw [he']; exact hw
    · rw [he']; exact he
end agree

/-! ## Reads of the root block and of bytes written earlier -/

/-- An access of `n` bytes from `a` inside the `size` bytes from `first` touches only bytes of
that range. -/
theorem inRange_of_inDataN {first a y : UInt64} {size n : Nat} (h : Lin.inDataN first size a n = true)
    (hy : Memory.InRange a n y) : Memory.InRange first size y := by
  simp only [Lin.inDataN, decide_eq_true_eq, Memory.InRange] at h hy ⊢
  grind

/-- An access that one reachable block holds touches only bytes of a reachable block. -/
theorem holds_reach {b : Blocks} {a y : UInt64} {n : Nat} (h : b.holds a n = true)
    (hy : Memory.InRange a n y) : ∃ blk ∈ b.reach, Memory.InRange blk.base blk.size y := by
  obtain ⟨blk, hb, hin⟩ := List.any_eq_true.1 h
  exact ⟨blk, hb, inRange_of_inDataN hin hy⟩

/-- The input buffers of an extern call whose buffers lie in reachable blocks are bytes of
reachable blocks. -/
theorem extReads_reach {b : Blocks} {f : Frame} {y : UInt64} :
    ∀ {args : List Flat.ExtArg}, Lin.extMemOk b f args = true → extReads f args y →
      ∃ blk ∈ b.reach, Memory.InRange blk.base blk.size y
  | [], _, hy => hy.elim
  | a :: as, hm, hy => by
    cases a <;> simp only [Lin.extMemOk, Bool.and_eq_true, extReads] at hm hy
    case mem a n => exact hy.elim (holds_reach hm.1) (extReads_reach hm.2)
    all_goals first | exact extReads_reach hm hy | exact extReads_reach hm.2 hy

/-- A byte that a step reads lies in a block that the step's state may reach. -/
theorem stepReads_reach {V : Lin.Prog} {s : State} {y : UInt64} (h : stepReads V s y) :
    ∃ blk ∈ s.blocks.reach, Memory.InRange blk.base blk.size y := by
  cases hf : V.funs[s.fn]? with
  | none => simp [stepReads, hf] at h
  | some fn =>
    cases hc : fn.code[s.pc]? with
    | none => simp [stepReads, hf, hc] at h
    | some i =>
      simp only [stepReads, hf, hc] at h
      cases i <;> first
        | exact h.elim
        | exact holds_reach (by simpa [Lin.Instr.memOk] using h.1) h.2
        | exact extReads_reach (by simpa [Lin.Instr.memOk] using h.1) h.2

/-- A step of the open run keeps the lent blocks, and each live block after it was live before
or is the block of an own function's call, whose bytes the step writes. -/
theorem ostep_live {cm : CostModel} {V : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s t : State}
    (ht : ostep cm V I oracle s = some t) :
    t.blocks.lent = s.blocks.lent ∧ ∀ blk ∈ t.blocks.live, blk ∈ s.blocks.live ∨
      (s.world.halted = false ∧ ∀ y, Memory.InRange blk.base blk.size y → stepWrites V I oracle s y) := by
  unfold ostep at ht
  split at ht
  · cases ht; exact ⟨rfl, fun blk hb => .inl hb⟩
  rename_i hw
  have hw : s.world.halted = false := by simpa using hw
  split at ht
  · -- a call of an import counts a call and keeps the blocks
    cases ht; exact ⟨rfl, fun blk hb => .inl hb⟩
  rename_i himp
  simp only [Lin.step, hw, Bool.false_eq_true, ↓reduceIte] at ht
  split at ht
  · cases ht
  rename_i fn hf
  split at ht
  · cases ht
  rename_i i hc
  split at ht
  case isFalse => cases ht
  cases i <;> simp only [Lin.exec] at ht
  case call g args d _ =>
    -- an own function's call pushes the block that the stack oracle fills
    cases ht
    have hg : I g = none := by
      cases hg : I g with
      | none => rfl
      | some im => simp [impAt, hf, hc, hg] at himp
    refine ⟨rfl, fun blk hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact .inr ⟨hw, fun y hy => by simpa [stepWrites, hf, hc, hg, Blocks.push] using hy⟩
    · exact .inl hb
  case ret _ =>
    -- a return pops a block
    split at ht
    · cases ht
    cases ht
    refine ⟨Blocks.lent_pop _, fun blk hb => .inl ?_⟩
    unfold Blocks.pop at hb
    split at hb
    · exact hb
    · rename_i c cs hsv
      simp only [Blocks.live, hsv] at hb ⊢
      exact List.mem_cons_of_mem _ hb
  all_goals (cases ht; exact ⟨rfl, fun blk hb => .inl hb⟩)

/-- A byte the first `n` steps write is written by the first `n'` steps when `n ≤ n'`. -/
theorem writtenBy_mono {cm : CostModel} {V : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s₀ : State}
    {n n' : Nat} {y : UInt64} (hn : n ≤ n') (h : WrittenBy cm V I oracle s₀ n y) :
    WrittenBy cm V I oracle s₀ n' y :=
  let ⟨k, x, hk, hx, hw, hwr⟩ := h
  ⟨k, x, by omega, hx, hw, hwr⟩

/-- A byte that a step reads, at a state whose calls of imports lend bytes in its blocks, lies in a
block that the state reaches. -/
theorem stepReadsI_reach {V : Lin.Prog} {I : ImpMap} {s : State} {y : UInt64} (hL : LendsAt V I s)
    (h : stepReadsI V I s y) : ∃ blk ∈ s.blocks.reach, Memory.InRange blk.base blk.size y := by
  rcases h with h | ⟨im, args, d, hi, hy⟩
  · exact stepReads_reach h
  · exact (hL im args d hi).inBlocks y hy

/-- The open run from an entry whose blocks are the root block `root` and the lent blocks `lent`
reads, at each running state whose calls of imports lend bytes in its blocks, only bytes of `root`,
bytes of a lent block or bytes it wrote earlier. A step reads only bytes of reachable blocks, because
Lin gets stuck on any other access and the state's calls lend only such bytes, and the run keeps
its lent blocks and pushes only blocks whose bytes the stack oracle writes, so every reachable block
is the root, a lent block or a block written whole when it was pushed. -/
theorem readsIn_lent (cm : CostModel) (V : Lin.Prog) (I : ImpMap) (oracle : Oracle)
    (g : Nat) (f : Frame) (h : Heap) (w : World) (st : Millipede.Start) (lent : List Block) :
    ∀ k x, (osem cm V I).run oracle (linEntry g f h w { Blocks.start st with lent := lent }) k = some x →
      LendsAt V I x → ∀ y, stepReadsI V I x y →
      (Memory.InRange st.root.base st.root.size y ∨ ∃ blk ∈ lent, Memory.InRange blk.base blk.size y) ∨
        WrittenBy cm V I oracle (linEntry g f h w { Blocks.start st with lent := lent }) k y := by
  let s₀ := linEntry g f h w { Blocks.start st with lent := lent }
  -- every reached state keeps the lent blocks, and each of its live blocks is the root or written
  have inv : ∀ k x, (osem cm V I).run oracle s₀ k = some x → x.blocks.lent = lent ∧
      ∀ blk ∈ x.blocks.live, blk = st.root ∨
        ∀ y, Memory.InRange blk.base blk.size y → WrittenBy cm V I oracle s₀ k y := by
    intro k
    induction k with
    | zero =>
      intro x hx; cases hx
      exact ⟨rfl, fun blk hb => .inl (by simpa [s₀, linEntry, Blocks.live, Blocks.start] using hb)⟩
    | succ k ih =>
      intro t ht
      rw [Sem.run_succ_right] at ht
      cases hx : (osem cm V I).run oracle s₀ k with
      | none => rw [hx] at ht; cases ht
      | some x =>
        rw [hx, Option.bind_some] at ht
        obtain ⟨hl, hlive⟩ := ih x hx
        obtain ⟨hl', hstep⟩ := ostep_live (cm := cm) ht
        refine ⟨hl'.trans hl, fun blk hb => ?_⟩
        rcases hstep blk hb with hb | ⟨hw, hwr⟩
        · exact (hlive blk hb).imp_right fun H y hy => writtenBy_mono (Nat.le_succ k) (H y hy)
        · exact .inr fun y hy => ⟨k, x, Nat.lt_succ_self k, hx, hw, hwr y hy⟩
  intro k x hx hL y hy
  obtain ⟨blk, hb, hin⟩ := stepReadsI_reach hL hy
  obtain ⟨hl, hlive⟩ := inv k x hx
  rcases List.mem_append.1 hb with hb' | hb'
  · rcases hlive blk hb' with rfl | H
    · exact .inl (.inl hin)
    · exact .inr (H y hin)
  · rw [hl] at hb'; exact .inl (.inr ⟨blk, hb', hin⟩)

/-- The open run from an entry whose blocks are the root block and the lent blocks `lent`, all of
whose calls of imports lend bytes in its blocks, reads only bytes of the root, bytes of a lent block
or bytes it wrote earlier (`readsIn_lent`). -/
theorem writtenBeforeRead_lent {cm : CostModel} {V : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {st : Millipede.Start} {lent : List Block}
    (hL : CallsLend cm V I oracle (linEntry g f h w { Blocks.start st with lent := lent })) :
    WrittenBeforeRead cm V I oracle
      (fun y => Memory.InRange st.root.base st.root.size y ∨ ∃ blk ∈ lent, Memory.InRange blk.base blk.size y)
      (linEntry g f h w { Blocks.start st with lent := lent }) :=
  fun k x hx hw y hy => readsIn_lent cm V I oracle g f h w st lent k x hx (hL k x hx hw) y hy

end Millipede.Comp.X64
