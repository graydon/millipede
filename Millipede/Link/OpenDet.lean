module

public import Millipede.Link.OpenRun

@[expose] public section

/-!
# The end of an open run

The open semantics of a module is deterministic, so a run from one state reaches at most one state
at which it stops. A run stops at a halted state, which stutters, or at `ret` of the function it
entered with nothing suspended, where no step is defined. `ofinal_unique` proves that two runs from
one state that both reach such a state reach the same one.

Two runs whose entry frames differ only at locations dead at the entry also end alike. The
relation `ORel` holds between two states that agree on every live location, or that have both
halted with one world, memory and clock. It survives each step of the open semantics when each
import reads only the argument words of the locations live at its entry and returns as many words
as its stub when it does not halt. `oreturns_unique` combines the two facts: the open calls of one
function from two such frames end with the same clock, memory and world, and with the same returned
words unless they halt.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-- State `s` of program `P` is where an open run stops: its world has halted, or it is at `ret`
with no activation suspended. -/
def OFinal (P : Lin.Prog) (s : State) : Prop :=
  s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret

/-- A running state at `ret` with nothing suspended takes no step of the open semantics. -/
theorem ostep_ret {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s : State} {fn : Lin.Fn} (hw : s.world.halted = false) (hst : s.stack = [])
    (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some .ret) :
    ostep costModel D P I oracle s = none := by
  have himp : impAt P I s = none := by simp [impAt, hf, hi]
  simp only [ostep, hw, Bool.false_eq_true, ite_false, himp]
  rw [Lin.step_fetch hw hf hi rfl]
  simp [Lin.exec, hst]

/-- A halted state stays where it is for any number of steps of the open semantics. -/
theorem orun_halted {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s : State} (hh : s.world.halted = true) : ∀ n, (osem costModel D P I).run oracle s n = some s
  | 0 => rfl
  | n + 1 => by
    rw [Sem.run_succ]
    have : ostep costModel D P I oracle s = some s := by simp [ostep, hh]
    simp only [this, Option.bind_some]
    exact orun_halted hh n

/-- From a state where an open run stops, a further run reaches only that state. -/
theorem orun_from_final {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s t : State} (hs : OFinal P s) {n : Nat} (h : (osem costModel D P I).run oracle s n = some t) : t = s := by
  rcases hs with hh | ⟨fn, hst, hf, hi⟩
  · rw [orun_halted hh n] at h; cases h; rfl
  · cases n with
    | zero => cases h; rfl
    | succ n =>
      by_cases hh : s.world.halted = true
      · rw [orun_halted hh] at h; cases h; rfl
      · rw [Sem.run_succ] at h
        have : ostep costModel D P I oracle s = none := ostep_ret (Bool.eq_false_iff.2 hh) hst hf hi
        change (ostep costModel D P I oracle s).bind _ = _ at h
        rw [this] at h; cases h

/-- Two runs of the open semantics from one state that both reach a state where a run stops reach
the same state, because the semantics is deterministic and nothing steps on from such a state. -/
theorem ofinal_unique {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {x s t : State} {n m : Nat} (hn : (osem costModel D P I).run oracle x n = some s) (hs : OFinal P s)
    (hm : (osem costModel D P I).run oracle x m = some t) (ht : OFinal P t) : t = s := by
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
theorem oreturns_unique {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {o o' : Outcome} {clk clk' : Nat}
    (h1 : OReturns costModel D P I oracle g f h w o clk) (h2 : OReturns costModel D P I oracle g f h w o' clk') :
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
`lf`, or have both halted with one world, memory and clock. -/
def ORel (P : Lin.Prog) (lf : RegAlloc.LiveFn) (s u : State) : Prop :=
  RegAlloc.Live.R P (lf.live P) s u ∨
    (s.world.halted = true ∧ u.world = s.world ∧ u.mem = s.mem ∧ u.clock = s.clock)

/-- Each import of `I` reads only the argument words of the locations live at its entry under the
live sets `lf`, and on an entry that meets its precondition and whose world does not halt, it
returns as many words as function `g` of `P` returns (proof-only). A module's view gives each
import a stub that returns the words of the import's signature. -/
def ImpsFlex (P : Lin.Prog) (lf : RegAlloc.LiveFn) (I : List Imp) : Prop :=
  ∀ g im, I[g]? = some im → im.ReadsLive (lf.live P) g ∧
    ∀ oracle D vs h w, w.halted = false → im.pre oracle D vs h w → (im.mean oracle D vs h w).world.halted = false →
      (im.mean oracle D vs h w).rets.length = RegAlloc.retLen P g

/-- The import called at a state depends only on its function and position. -/
theorem impAt_congr {P : Lin.Prog} {I : List Imp} {s u : State} (hf : u.fn = s.fn)
    (hp : u.pc = s.pc) : impAt P I u = impAt P I s := by
  simp only [impAt, hf, hp]

/-- One step of the open semantics from states related by `ORel` is matched by one step to
related states, when a call of an import at the first state meets the import's precondition. -/
theorem ostep_flex {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    (hI : ImpsFlex P lf I) {oracle : Oracle} {s u s' : State} (hR : ORel P lf s u)
    (hpre : ∀ im args d, s.world.halted = false → impAt P I s = some (im, args, d) →
      im.pre oracle D (args.map (Operand.eval s.frame)) s.mem s.world)
    (hs : ostep costModel D P I oracle s = some s') : ∃ u', ostep costModel D P I oracle u = some u' ∧ ORel P lf s' u' := by
  rcases hR with hR | ⟨hh, hw, hm, hc⟩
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
      refine ⟨im.exec D oracle args d u, by simp [ostep, hwu', hia, himp], ?_⟩
      obtain ⟨fn, g, hf, hi, hI'⟩ := impAt_eq_some.1 himp
      have hck : ∀ lv, lf.live P = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true :=
        fun lv h => lf.ok P lv h
      obtain ⟨hrd, hlen⟩ := hI g im hI'
      have hv := args_flex hck hR hf hi
      obtain ⟨humem, -⟩ := R_mem hR
      obtain ⟨hmean, hcost, -⟩ := hrd oracle D _ _ hv s.mem s.world
      by_cases hho : (im.mean oracle D (args.map (Operand.eval s.frame)) s.mem s.world).world.halted = true
      · refine .inr ⟨hho, ?_, ?_, ?_⟩ <;>
          simp only [Imp.exec, humem, hwu, hmean, hcost, (R_mem hR).2]
      · refine .inl (imp_flex hck hR hf hi hrd D oracle ?_)
        rw [humem, hwu, ← hmean]
        exact hlen oracle D _ s.mem s.world hw (hpre im args d hw himp) (Bool.eq_false_iff.2 hho)
    | none =>
      simp only [ostep, hw, Bool.false_eq_true, ite_false, himp] at hs
      obtain ⟨u', hu', hR'⟩ := (RegAlloc.Live.flex P lf).step hR hs
      exact ⟨u', by simp only [ostep, hwu', Bool.false_eq_true, ite_false, hia, himp]; exact hu', .inl hR'⟩
  · have e : s' = s := by simp only [ostep, hh, ite_true, Option.some.injEq] at hs; exact hs.symm
    subst e
    exact ⟨u, by simp [ostep, hw, hh], .inr ⟨hh, hw, hm, hc⟩⟩

/-- A run of the open semantics from states related by `ORel` is matched by a run of the same
length to related states, when every call of an import that the first run makes meets the
import's precondition. -/
theorem orun_flex {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    (hI : ImpsFlex P lf I) {oracle : Oracle} :
    ∀ (n : Nat) {s u s' : State}, ORel P lf s u → CallsMeet costModel D P I oracle s →
      (osem costModel D P I).run oracle s n = some s' →
      ∃ u', (osem costModel D P I).run oracle u n = some u' ∧ ORel P lf s' u'
  | 0, _, u, _, hR, _, h => by cases h; exact ⟨u, rfl, hR⟩
  | n + 1, s, u, s', hR, hC, h => by
    rw [Sem.run_succ] at h ⊢
    cases hs : ostep costModel D P I oracle s with
    | none => change (ostep costModel D P I oracle s).bind _ = _ at h; rw [hs] at h; cases h
    | some s₁ =>
      change (ostep costModel D P I oracle s).bind _ = _ at h
      rw [hs, Option.bind_some] at h
      obtain ⟨u₁, hu₁, hR₁⟩ := ostep_flex hI hR (fun im args d hw hi => hC 0 s im args d rfl hw hi) hs
      have hu₁' : (osem costModel D P I).step oracle u = some u₁ := hu₁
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
    (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) (h : Heap) (w : World) :
    ORel P lf (linEntry g f h w) (linEntry g f' h w) := by
  refine .inl ?_
  rw [hlv]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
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
theorem oreturns_flex {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp}
    {lf : RegAlloc.LiveFn} {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv)
    (hI : ImpsFlex P lf I) {oracle : Oracle} {g : Nat} {f f' : Frame}
    (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Heap} {w : World} {o o' : Outcome}
    {clk clk' : Nat} (h1 : OReturns costModel D P I oracle g f h w o clk)
    (hC : CallsMeet costModel D P I oracle (linEntry g f h w))
    (h2 : OReturns costModel D P I oracle g f' h w o' clk') :
    clk' = clk ∧ o'.bytes = o.bytes ∧ o'.world = o.world ∧
      (o.world.halted = false → o'.rets = o.rets) := by
  obtain ⟨n, s, hr, hclk, hmem, hwo, hend⟩ := h1
  obtain ⟨m, t, hr', hclk', hmem', hwo', hend'⟩ := h2
  have hfs : OFinal P s := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  obtain ⟨u, hu, hR⟩ := orun_flex hI n (orel_entry hlv hag h w) hC hr
  have hft : OFinal P t := hend'.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  have htu : t = u := ofinal_unique hu (hR.final hfs) hr' hft
  subst htu
  have hRw : t.world = s.world ∧ t.mem = s.mem ∧ t.clock = s.clock := by
    rcases hR with hR | ⟨-, hw, hm, hc⟩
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
  obtain ⟨-, -, hk⟩ := RegAlloc.fnOk_spec hok
  obtain ⟨ins', hi', hins⟩ := hk s.pc _ hi
  rw [hi] at hi'; cases hi'
  simp only [RegAlloc.instrOk] at hins
  exact RegAlloc.opsOk_eval hR'.frame hins

/-- The calls of imports that a run makes from a state related by `ORel` to the start of a run
that stops meet the imports' preconditions when the calls of the run that stops do. Up to the
stop the two runs stay related, and related states call one import with the same live argument
words, memory and world; after the stop the second run stays where it stopped. -/
theorem callsMeet_flex {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp}
    {lf : RegAlloc.LiveFn} (hI : ImpsFlex P lf I) {oracle : Oracle} {s u e : State} {n : Nat}
    (hR : ORel P lf s u) (hC : CallsMeet costModel D P I oracle s) (hn : (osem costModel D P I).run oracle s n = some e)
    (he : OFinal P e) : CallsMeet costModel D P I oracle u := by
  have hck : ∀ lv, lf.live P = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true :=
    fun lv h => lf.ok P lv h
  -- the calls of the second run up to the stop are calls of related states
  have hle : ∀ m y im args d, m ≤ n → (osem costModel D P I).run oracle u m = some y → y.world.halted = false →
      impAt P I y = some (im, args, d) → im.pre oracle D (args.map (Operand.eval y.frame)) y.mem y.world := by
    intro m y im args d hm hy hyw hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := osem costModel D P I) hm (by rw [hn]; rfl))
    obtain ⟨y', hy', hRxy⟩ := orun_flex hI m hR hC hx
    rw [hy] at hy'; cases hy'
    rcases hRxy with hRxy | ⟨hh, hw, -, -⟩
    · obtain ⟨hfu, hpcu, hwu⟩ := (RegAlloc.Live.flex P lf).same hRxy
      have hix : impAt P I x = some (im, args, d) := by rw [← impAt_congr hfu hpcu]; exact hi
      obtain ⟨fn, g, hf, hc, hI'⟩ := impAt_eq_some.1 hix
      have hxw : x.world.halted = false := by rw [← hwu]; exact hyw
      have hp := hC m x im args d hx hxw hix
      obtain ⟨hmem, -⟩ := R_mem hRxy
      rw [hmem, hwu, ← ((hI g im hI').1 oracle D _ _ (args_flex hck hRxy hf hc) x.mem x.world).2.2]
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
theorem ostep_bottom {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    {root : Nat} {s s' : State} (h : ostep costModel D P I oracle s = some s')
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
theorem orun_root {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {n : Nat} {s : State}
    (hr : (osem costModel D P I).run oracle (linEntry g f h w) n = some s) (hst : s.stack = []) : s.fn = g := by
  suffices ∀ n (x s : State), Bottom g x.fn x.stack → (osem costModel D P I).run oracle x n = some s →
      Bottom g s.fn s.stack by
    have := this n (linEntry g f h w) s (show Bottom g g [] from rfl) hr
    rw [hst] at this; exact this
  intro n
  induction n with
  | zero => intro x s hb h; cases h; exact hb
  | succ n ih =>
    intro x s hb h
    rw [Sem.run_succ] at h
    cases hs : ostep costModel D P I oracle x with
    | none => change (ostep costModel D P I oracle x).bind _ = _ at h; rw [hs] at h; cases h
    | some x₁ =>
      change (ostep costModel D P I oracle x).bind _ = _ at h
      rw [hs, Option.bind_some] at h
      exact ih x₁ s (ostep_bottom hs hb) h

end Millipede.Comp.X64
