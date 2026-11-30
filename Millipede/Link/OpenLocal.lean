module

public import Millipede.Link.OpenDet

@[expose] public section

/-!
# Open runs from memories that agree on the data region

A Lin step touches memory only inside the data region `[D, D + M)`, because a load or a store
outside it is stuck. Two open runs whose states differ only in memory, where the memories agree
on the data region, therefore make the same steps, when each extern call and each call of an
import also reads and writes only bytes of that region. `MRel` is that relation of states, and
`ostep_local` shows that one step keeps it. `oreturns_local` lifts it to an open call: from a
memory that agrees with the entry memory on the region, the call ends with the same clock,
world and returned words, and with a memory that agrees on the region.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-- Heaps `h` and `h'` agree on the `M` bytes from address `D`. -/
def HAgree (D : UInt64) (M : Nat) (h h' : Heap) : Prop :=
  ∀ y, Memory.InRange D M y → h' y = h y

/-- Byte `i` of an access of `n` bytes inside the data region lies in the region. -/
theorem inRange_of_inDataN {D a : UInt64} {M n i : Nat} (h : Lin.inDataN D M a n = true)
    (hi : i < n) : Memory.InRange D M (a + UInt64.ofNat i) := by
  simp only [Lin.inDataN, decide_eq_true_eq] at h
  have := a.toNat_lt; have := D.toNat_lt
  have hg : (UInt64.ofNat i).toNat = i % 2 ^ 64 := UInt64.toNat_ofNat ..
  simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_add, hg]
  omega

/-- A byte of a data region that does not wrap is a one-byte access inside the region. -/
theorem inDataN_of_inRange {D y : UInt64} {M : Nat} (hDM : D.toNat + M ≤ 2 ^ 64)
    (h : Memory.InRange D M y) : Lin.inDataN D M y 1 = true := by
  simp only [Memory.InRange, UInt64.toNat_sub] at h
  have := y.toNat_lt; have := D.toNat_lt
  simp only [Lin.inDataN, decide_eq_true_eq]
  by_cases hyb : D.toNat ≤ y.toNat
  · rw [show 2 ^ 64 - D.toNat + y.toNat = 2 ^ 64 + (y.toNat - D.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- A byte of a region of `n` bytes at `B` that lies inside the region of `M` bytes at `D` lies in
the latter. -/
theorem inRange_mono {D B y : UInt64} {M n : Nat} (h1 : D.toNat ≤ B.toNat)
    (h2 : B.toNat + n ≤ D.toNat + M) (hy : Memory.InRange B n y) : Memory.InRange D M y := by
  have := y.toNat_lt; have := D.toNat_lt; have := B.toNat_lt
  simp only [Memory.InRange, UInt64.toNat_sub] at hy ⊢
  omega

theorem foldr_congr_mem {l : List Nat} {f g : Nat → UInt64 → UInt64} (h : ∀ i ∈ l, f i = g i)
    (z : UInt64) : l.foldr f z = l.foldr g z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [h a List.mem_cons_self, ih fun i hi => h i (List.mem_cons_of_mem _ hi)]

/-- A load inside the data region reads the same word from heaps that agree there. -/
theorem HAgree.load {D : UInt64} {M : Nat} {h h' : Heap} (hA : HAgree D M h h') {w : Flat.Width}
    {a : UInt64} (hm : Lin.inData D M a w = true) : h'.load w a = h.load w a := by
  cases w with
  | w8 =>
    have := hA a (by simpa using inRange_of_inDataN (i := 0) hm (by decide))
    simp only [Flat.Heap.load, this]
  | w64 =>
    simp only [Flat.Heap.load]
    exact foldr_congr_mem (fun i hi => by
      rw [hA _ (inRange_of_inDataN hm (by simpa [Flat.Width.bytes] using hi))]) 0

theorem store8_at {h h' : Heap} {y : UInt64} (e : h' y = h y) (a : UInt64) (b : UInt8) :
    h'.store8 a b y = h.store8 a b y := by
  simp [Flat.Heap.store8, e]

/-- A store changes each byte the same way in any heap, so heaps that agree on a byte agree on it
after the store. -/
theorem store_at {h h' : Heap} {y : UInt64} (e : h' y = h y) (w : Flat.Width) (a v : UInt64) :
    h'.store w a v y = h.store w a v y := by
  cases w with
  | w8 => exact store8_at e _ _
  | w64 =>
    simp only [Flat.Heap.store]
    generalize List.range 8 = l
    induction l generalizing h h' with
    | nil => exact e
    | cons i l ih => exact ih (store8_at e _ _)

/-- Every extern call of program `P`, whose buffers lie inside the data region of `M` bytes at
`D`, returns the same word and world from heaps that agree on the region, and leaves heaps that
agree there (proof-only). -/
def ExtLocal (D : UInt64) (M : Nat) (P : Lin.Prog) : Prop :=
  ∀ (i : Nat) (fn : Lin.Fn), P.funs[i]? = some fn → ∀ sym nr x args c, Instr.ext sym nr x args c ∈ fn.code →
    ∀ oracle f (h h' : Heap) w, Lin.extMemOk D M f args = true → HAgree D M h h' →
      (Flat.extRun oracle sym nr args f h' w).1 = (Flat.extRun oracle sym nr args f h w).1 ∧
      (Flat.extRun oracle sym nr args f h' w).2.2 = (Flat.extRun oracle sym nr args f h w).2.2 ∧
      HAgree D M (Flat.extRun oracle sym nr args f h w).2.1 (Flat.extRun oracle sym nr args f h' w).2.1

/-- The input buffers of an extern call that lie in the data region are read alike from heaps
that agree there. -/
theorem extBytes_local {D : UInt64} {M : Nat} {h h' : Heap} (hA : HAgree D M h h') (f : Frame) :
    ∀ args, Lin.extMemOk D M f args = true → Flat.extBytes h' f args = Flat.extBytes h f args
  | [], _ => rfl
  | .word _ :: as, hm => extBytes_local hA f as hm
  | .bytes _ :: as, hm => by
    simp only [Flat.extBytes, extBytes_local hA f as hm]
  | .mem a n :: as, hm => by
    simp only [Lin.extMemOk, Bool.and_eq_true] at hm
    simp only [Flat.extBytes, Flat.Heap.read, extBytes_local hA f as hm.2]
    congr 1
    exact List.map_congr_left fun i hi => hA _ (inRange_of_inDataN hm.1 (List.mem_range.1 hi))
  | .out _ :: as, hm => extBytes_local hA f as hm
  | .outMem _ _ :: as, hm => by
    simp only [Lin.extMemOk, Bool.and_eq_true] at hm
    exact extBytes_local hA f as hm.2

/-- Writing a byte list changes each byte the same way in any heap. -/
theorem writeBytes_at {y : UInt64} : ∀ (bs : List UInt8) (a : UInt64) {h h' : Heap},
    h' y = h y → h'.writeBytes a bs y = h.writeBytes a bs y
  | [], _, _, _, e => e
  | _ :: bs, _, _, _, e => writeBytes_at bs _ (store8_at e _ _)

/-- Every extern call is local to the data region when its buffers lie there: it reads only its
input buffers, which lie in the region, and its write of the output buffer changes each byte the
same way in any heap. -/
theorem extLocal (D : UInt64) (M : Nat) (P : Lin.Prog) : ExtLocal D M P := by
  intro _ _ _ sym nr _ args _ _ oracle f h h' w hm hA
  have hb := extBytes_local hA f args hm
  unfold Flat.extRun
  split
  · simp only [hb]; exact ⟨trivial, trivial, hA⟩
  · simp only [hb]
    exact ⟨trivial, trivial, fun y hy => writeBytes_at _ _ (hA y hy)⟩

/-- Import `im`, called with region base `D` and argument words `vs`, answers the same words,
world and cost from heaps that agree on the data region of `M` bytes at `D`, leaves heaps
that agree there, and meets its precondition from one heap exactly when from the other
(proof-only). -/
def Imp.Local (im : Imp) (D : UInt64) (M : Nat) (vs : List UInt64) : Prop :=
  ∀ oracle (h h' : Heap) w, HAgree D M h h' →
    (im.mean oracle D vs h' w).rets = (im.mean oracle D vs h w).rets ∧
    (im.mean oracle D vs h' w).world = (im.mean oracle D vs h w).world ∧
    HAgree D M (im.mean oracle D vs h w).bytes (im.mean oracle D vs h' w).bytes ∧
    im.cost oracle D vs h' w = im.cost oracle D vs h w ∧
    (im.pre oracle D vs h' w ↔ im.pre oracle D vs h w)

/-- State `u` is state `s` with a memory that agrees with `s`'s on the data region of `M` bytes
at `D`. -/
def MRel (D : UInt64) (M : Nat) (s u : State) : Prop :=
  u.fn = s.fn ∧ u.pc = s.pc ∧ u.frame = s.frame ∧ u.stack = s.stack ∧ u.world = s.world ∧
    u.clock = s.clock ∧ HAgree D M s.mem u.mem

theorem MRel.eq {D : UInt64} {M : Nat} {s u : State} (h : MRel D M s u) :
    u = { s with mem := u.mem } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  cases u; cases s; simp_all

/-- An instruction whose memory access lies in the data region executes alike on two states that
differ only in memories agreeing on the region, when its extern calls are local. -/
theorem exec_local {costModel : CostModel} {D : UInt64} {M : Nat} {oracle : Oracle} {fn : Lin.Fn} {i : Instr}
    {s s' : State} {m : Heap}
    (hext : ∀ sym nr x args c, i = .ext sym nr x args c →
      ∀ f (h h' : Heap) w, Lin.extMemOk D M f args = true → HAgree D M h h' →
      (Flat.extRun oracle sym nr args f h' w).1 = (Flat.extRun oracle sym nr args f h w).1 ∧
      (Flat.extRun oracle sym nr args f h' w).2.2 = (Flat.extRun oracle sym nr args f h w).2.2 ∧
      HAgree D M (Flat.extRun oracle sym nr args f h w).2.1 (Flat.extRun oracle sym nr args f h' w).2.1)
    (hm : i.memOk D M s.frame = true) (hA : HAgree D M s.mem m)
    (h : Lin.exec costModel D oracle fn i s = some s') :
    ∃ u', Lin.exec costModel D oracle fn i { s with mem := m } = some u' ∧ MRel D M s' u' := by
  obtain ⟨fnum, pc, fr, st, mem, w, clk⟩ := s
  cases i <;> simp only [Lin.exec, Option.some.injEq] at h
  case load wd x a off =>
    subst h
    simp only [Lin.Instr.memOk] at hm
    exact ⟨_, rfl, rfl, rfl, by simp only [HAgree.load hA hm], rfl, rfl, rfl, hA⟩
  case store wd a off b =>
    subst h
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => store_at (hA y hy) _ _ _⟩
  case ext sym nr x args c =>
    subst h
    obtain ⟨e1, e2, e3⟩ := hext sym nr x args c rfl fr mem m w hm hA
    exact ⟨_, rfl, rfl, rfl, by simp only [e1], rfl, e2, rfl, e3⟩
  case ret =>
    cases st with
    | nil => simp at h
    | cons a st =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA⟩
  all_goals (subst h; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA⟩)

/-- One step of the open semantics from states related by `MRel` is matched by one step to
related states, when the extern calls of `P` are local and the import that `s` calls, if any, is
local with the argument words it is given. -/
theorem ostep_local {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    (hext : ExtLocal D P.mem P) {s u s' : State}
    (himp : ∀ im args d, impAt P I s = some (im, args, d) →
      im.Local D P.mem (args.map (Operand.eval s.frame)))
    (hR : MRel D P.mem s u) (hs : ostep costModel D P I oracle s = some s') :
    ∃ u', ostep costModel D P I oracle u = some u' ∧ MRel D P.mem s' u' := by
  have hu := hR.eq
  have hA := hR.2.2.2.2.2.2
  generalize u.mem = m at hu hA
  subst hu
  by_cases hh : s.world.halted = true
  · have e : s' = s := by simp only [ostep, hh, ite_true, Option.some.injEq] at hs; exact hs.symm
    rw [e]
    refine ⟨{ s with mem := m }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hA⟩
    simp [ostep, hh]
  have hw : s.world.halted = false := Bool.eq_false_iff.2 hh
  have hia : impAt P I { s with mem := m } = impAt P I s := impAt_congr rfl rfl
  cases hi : impAt P I s with
  | some x =>
    obtain ⟨im, args, d⟩ := x
    simp only [ostep, hw, Bool.false_eq_true, ite_false, hi, Option.some.injEq] at hs
    subst hs
    obtain ⟨e1, e2, e3, e4, -⟩ := himp im args d hi oracle s.mem m s.world hA
    refine ⟨im.exec D oracle args d { s with mem := m },
      by simp only [ostep, hw, Bool.false_eq_true, ite_false, hia, hi],
      rfl, rfl, by simp only [Imp.exec, e1], rfl, by simp only [Imp.exec, e2],
      by simp only [Imp.exec, e4], e3⟩
  | none =>
    simp only [ostep, hw, Bool.false_eq_true, ite_false, hi] at hs
    unfold Lin.step at hs
    simp only [hw, Bool.false_eq_true, ite_false] at hs
    split at hs
    · cases hs
    · rename_i fn hf
      split at hs
      · cases hs
      · rename_i i hc
        split at hs
        · rename_i hm
          obtain ⟨u', hu', hR'⟩ := exec_local (fun sym nr x args c he f h h' w =>
            hext s.fn fn hf sym nr x args c (he ▸ List.mem_of_getElem? hc) oracle f h h' w) hm hA hs
          refine ⟨u', ?_, hR'⟩
          simp only [ostep, hw, Bool.false_eq_true, ite_false, hia, hi]
          rw [Lin.step_fetch (s := { s with mem := m }) hw hf hc hm]
          exact hu'
        · cases hs

/-- A run of the open semantics from states related by `MRel` is matched by a run of the same
length to related states, when the extern calls of `P` are local and every import that the first
run calls is local with the argument words it is given. -/
theorem orun_local {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    (hext : ExtLocal D P.mem P) :
    ∀ (n : Nat) {s u s' : State},
      (∀ k x, (osem costModel D P I).run oracle s k = some x → ∀ im args d, impAt P I x = some (im, args, d) →
        im.Local D P.mem (args.map (Operand.eval x.frame))) →
      MRel D P.mem s u → (osem costModel D P I).run oracle s n = some s' →
      ∃ u', (osem costModel D P I).run oracle u n = some u' ∧ MRel D P.mem s' u'
  | 0, _, u, _, _, hR, h => by cases h; exact ⟨u, rfl, hR⟩
  | n + 1, s, u, s', himp, hR, h => by
    rw [Sem.run_succ] at h ⊢
    cases hs : ostep costModel D P I oracle s with
    | none => change (ostep costModel D P I oracle s).bind _ = _ at h; rw [hs] at h; cases h
    | some s₁ =>
      change (ostep costModel D P I oracle s).bind _ = _ at h
      rw [hs, Option.bind_some] at h
      obtain ⟨u₁, hu₁, hR₁⟩ := ostep_local hext (himp 0 s rfl) hR hs
      have hu₁' : (osem costModel D P I).step oracle u = some u₁ := hu₁
      rw [hu₁', Option.bind_some]
      refine orun_local hext n (fun k x hx => himp (k + 1) x ?_) hR₁ h
      rw [Sem.run_succ]
      change (ostep costModel D P I oracle s).bind _ = _
      rw [hs, Option.bind_some]; exact hx

/-- The calls of imports that a run makes from a state related by `MRel` to the start of a run
that stops meet the imports' preconditions when the calls of the run that stops do, and the extern
calls of `P` and the imports that run calls are local. Up to the stop the two runs stay related,
and related states call one import with the same argument words and world and with memories that
agree on the region; after the stop the second run stays where it stopped. -/
theorem callsMeet_local {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    (hext : ExtLocal D P.mem P) {s u e : State} {n : Nat}
    (himp : ∀ k x, (osem costModel D P I).run oracle s k = some x → ∀ im args d, impAt P I x = some (im, args, d) →
      im.Local D P.mem (args.map (Operand.eval x.frame)))
    (hR : MRel D P.mem s u) (hC : CallsMeet costModel D P I oracle s) (hn : (osem costModel D P I).run oracle s n = some e)
    (he : OFinal P e) : CallsMeet costModel D P I oracle u := by
  -- the calls of the second run up to the stop are calls of related states
  have hle : ∀ m y im args d, m ≤ n → (osem costModel D P I).run oracle u m = some y → y.world.halted = false →
      impAt P I y = some (im, args, d) → im.pre oracle D (args.map (Operand.eval y.frame)) y.mem y.world := by
    intro m y im args d hm hy hyw hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := osem costModel D P I) hm (by rw [hn]; rfl))
    obtain ⟨y', hy', hRxy⟩ := orun_local hext m himp hR hx
    rw [hy] at hy'; cases hy'
    obtain ⟨hfn, hpc, hfr, -, hw, -, hA⟩ := hRxy
    have hix : impAt P I x = some (im, args, d) := by rw [← impAt_congr hfn hpc]; exact hi
    have hp := hC m x im args d hx (by rw [← hw]; exact hyw) hix
    rw [hfr, hw]
    exact ((himp m x hx im args d hix oracle x.mem y.mem x.world hA).2.2.2.2).2 hp
  intro m y im args d hy hyw hi
  rcases Nat.le_total m n with hm | hm
  · exact hle m y im args d hm hy hyw hi
  · -- after the stop the second run stays at its state at the stop
    obtain ⟨y', hy', hRe⟩ := orun_local hext n himp hR hn
    have hfe : OFinal P y' := by
      obtain ⟨hfn, hpc, -, hst, hw, -, -⟩ := hRe
      rcases he with hh | ⟨fn, h1, h2, h3⟩
      · exact .inl (by rw [hw]; exact hh)
      · exact .inr ⟨fn, by rw [hst]; exact h1, by rw [hfn]; exact h2, by rw [hpc]; exact h3⟩
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Sem.run_add_of hy'] at hy
    rw [orun_from_final hfe hy] at hyw hi ⊢
    exact hle n y' im args d (Nat.le_refl _) hy' hyw hi

/-- The open call of function `g` from a heap that agrees with the entry heap on the data region
ends as the call from the entry heap does, with the same clock, world and returned words and a
heap that agrees on the region, when the extern calls of `P` are local and every import the call
makes is local with the argument words it is given. The calls of imports from the second heap
meet their preconditions when those from the entry heap do. -/
theorem oreturns_local {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    (hext : ExtLocal D P.mem P) {g : Nat} {f : Frame} {h h' : Heap} {w : World} {o : Outcome}
    {clk : Nat}
    (himp : ∀ k x, (osem costModel D P I).run oracle (linEntry g f h w) k = some x →
      ∀ im args d, impAt P I x = some (im, args, d) →
        im.Local D P.mem (args.map (Operand.eval x.frame)))
    (hA : HAgree D P.mem h h') (hr : OReturns costModel D P I oracle g f h w o clk)
    (hC : CallsMeet costModel D P I oracle (linEntry g f h w)) :
    ∃ bytes, OReturns costModel D P I oracle g f h' w ⟨o.rets, bytes, o.world⟩ clk ∧ HAgree D P.mem o.bytes bytes ∧
      CallsMeet costModel D P I oracle (linEntry g f h' w) := by
  obtain ⟨n, s, hrun, hclk, hmem, hwo, hend⟩ := hr
  obtain ⟨u, hu, hR⟩ := orun_local hext n (u := linEntry g f h' w) himp
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hA⟩ hrun
  have hA' := hR.2.2.2.2.2.2
  have he := hR.eq
  refine ⟨u.mem, ⟨n, u, hu, ?_, rfl, ?_, ?_⟩, by rw [← hmem]; exact hA',
    callsMeet_local hext himp ⟨rfl, rfl, rfl, rfl, rfl, rfl, hA⟩ hC hrun
      (hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩))⟩
  · rw [he]; exact hclk
  · rw [he]; exact hwo
  · rw [he]; exact hend

/-! ## Bytes outside the data region -/

/-- A step of Lin that does not stutter fetches an instruction whose memory access lies in the
data region and executes it. -/
theorem step_inv {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle} {s s' : State}
    (hw : s.world.halted = false) (h : Lin.step costModel D P oracle s = some s') :
    ∃ fn i, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some i ∧ i.memOk D P.mem s.frame = true ∧
      Lin.exec costModel D oracle fn i s = some s' := by
  unfold Lin.step at h
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i fn hf
    split at h
    · cases h
    · rename_i i hi
      split at h
      · exact ⟨fn, i, hf, hi, by assumption, h⟩
      · cases h

/-- Heap `h'` holds the bytes of heap `h` everywhere outside the `M` bytes from address `D`. -/
def HKeep (D : UInt64) (M : Nat) (h h' : Heap) : Prop :=
  ∀ y, ¬ Memory.InRange D M y → h' y = h y

theorem HKeep.trans {D : UInt64} {M : Nat} {h h' h'' : Heap} (h1 : HKeep D M h h')
    (h2 : HKeep D M h' h'') : HKeep D M h h'' := fun y hy => (h2 y hy).trans (h1 y hy)

theorem store8_keep {h : Heap} {a y : UInt64} (hne : a ≠ y) (b : UInt8) : h.store8 a b y = h y := by
  simp [Flat.Heap.store8, Ne.symm hne]

/-- Writing bytes from `a` leaves every byte it does not reach as it was. -/
theorem writeBytes_keep {y : UInt64} : ∀ (bs : List UInt8) (a : UInt64) {h : Heap},
    (∀ i < bs.length, a + UInt64.ofNat i ≠ y) → h.writeBytes a bs y = h y
  | [], _, _, _ => rfl
  | b :: bs, a, h, hne => by
    simp only [Flat.Heap.writeBytes]
    rw [writeBytes_keep bs (a + 1) fun i hi => by
      have := hne (i + 1) (by simp; omega)
      rwa [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_comm (UInt64.ofNat i),
        ← UInt64.add_assoc] at this]
    exact store8_keep (by simpa using hne 0 (by simp)) b

/-- A store leaves every byte outside the bytes it writes as it was. -/
theorem store_keep {h : Heap} {y : UInt64} (w : Flat.Width) (a v : UInt64)
    (hne : ∀ i < w.bytes, a + UInt64.ofNat i ≠ y) : h.store w a v y = h y := by
  cases w with
  | w8 => exact store8_keep (by simpa using hne 0 (by decide)) _
  | w64 =>
    simp only [Flat.Heap.store]
    have hl : ∀ i ∈ List.range 8, a + UInt64.ofNat i ≠ y := fun i hi =>
      hne i (by simpa [Flat.Width.bytes] using hi)
    generalize List.range 8 = l at hl
    induction l generalizing h with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons]
      rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
      exact store8_keep (hl i List.mem_cons_self) _

/-- Every extern call of program `P` whose buffers lie in the data region of `M` bytes at `D`
leaves every byte outside the region as it was (proof-only). -/
def ExtKeeps (D : UInt64) (M : Nat) (P : Lin.Prog) : Prop :=
  ∀ (i : Nat) (fn : Lin.Fn), P.funs[i]? = some fn → ∀ sym nr x args c, Instr.ext sym nr x args c ∈ fn.code →
    ∀ oracle f (h : Heap) w, Lin.extMemOk D M f args = true →
      HKeep D M h (Flat.extRun oracle sym nr args f h w).2.1

/-- An instruction whose memory access lies in the data region leaves every byte outside the
region as it was, when its extern call does. -/
theorem exec_keep {costModel : CostModel} {D : UInt64} {M : Nat} {oracle : Oracle} {fn : Lin.Fn} {i : Instr}
    {s s' : State}
    (hext : ∀ sym nr x args c, i = .ext sym nr x args c → ∀ f (h : Heap) w,
      Lin.extMemOk D M f args = true → HKeep D M h (Flat.extRun oracle sym nr args f h w).2.1)
    (hm : i.memOk D M s.frame = true) (h : Lin.exec costModel D oracle fn i s = some s') :
    HKeep D M s.mem s'.mem := by
  obtain ⟨fnum, pc, fr, st, mem, w, clk⟩ := s
  cases i <;> simp only [Lin.exec, Option.some.injEq] at h
  case store wd a off b =>
    subst h
    exact fun y hy => store_keep _ _ _ fun i hi heq =>
      hy (heq ▸ inRange_of_inDataN hm hi)
  case ext sym nr x args c =>
    subst h
    exact hext sym nr x args c rfl fr mem w hm
  case ret =>
    split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; exact fun _ _ => rfl
  all_goals (subst h; exact fun _ _ => rfl)

/-- One step of the open semantics leaves every byte outside the data region as it was, when the
extern calls of `P` do and so does the import that the state calls, if any. -/
theorem ostep_keep {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    (hext : ExtKeeps D P.mem P) {s s' : State}
    (himp : ∀ im args d, impAt P I s = some (im, args, d) →
      HKeep D P.mem s.mem (im.mean oracle D (args.map (Operand.eval s.frame)) s.mem s.world).bytes)
    (hs : ostep costModel D P I oracle s = some s') : HKeep D P.mem s.mem s'.mem := by
  unfold ostep at hs
  split at hs
  · cases hs; exact fun _ _ => rfl
  split at hs
  · rename_i im args d hi
    cases hs
    exact himp im args d hi
  obtain ⟨fn, i, hf, hi, hm, he⟩ := step_inv (Bool.eq_false_iff.2 ‹_›) hs
  exact exec_keep (fun sym nr x args c hc => hext _ fn hf sym nr x args c
    (hc ▸ List.mem_of_getElem? hi) oracle) hm he

/-- An open run leaves every byte outside the data region as it was, when the extern calls of
`P` do and so does every import the run calls. -/
theorem orun_keep {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    (hext : ExtKeeps D P.mem P) :
    ∀ (n : Nat) {s s' : State},
      (∀ k x, (osem costModel D P I).run oracle s k = some x → ∀ im args d, impAt P I x = some (im, args, d) →
        HKeep D P.mem x.mem (im.mean oracle D (args.map (Operand.eval x.frame)) x.mem x.world).bytes) →
      (osem costModel D P I).run oracle s n = some s' → HKeep D P.mem s.mem s'.mem
  | 0, _, _, _, h => by cases h; exact fun _ _ => rfl
  | n + 1, s, s', himp, h => by
    rw [Sem.run_succ] at h
    cases hs : ostep costModel D P I oracle s with
    | none => change (ostep costModel D P I oracle s).bind _ = _ at h; rw [hs] at h; cases h
    | some s₁ =>
      change (ostep costModel D P I oracle s).bind _ = _ at h
      rw [hs, Option.bind_some] at h
      refine (ostep_keep hext (himp 0 s rfl) hs).trans
        (orun_keep hext n (fun k x hx => himp (k + 1) x ?_) h)
      rw [Sem.run_succ]
      change (ostep costModel D P I oracle s).bind _ = _
      rw [hs, Option.bind_some]; exact hx

/-- An open call that returns leaves every byte outside the data region as it was at entry, when
the extern calls of `P` do and so does every import the call makes. -/
theorem oreturns_keep {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    (hext : ExtKeeps D P.mem P) {g : Nat} {f : Frame} {h : Heap} {w : World} {o : Outcome}
    {clk : Nat}
    (himp : ∀ k x, (osem costModel D P I).run oracle (linEntry g f h w) k = some x →
      ∀ im args d, impAt P I x = some (im, args, d) →
        HKeep D P.mem x.mem (im.mean oracle D (args.map (Operand.eval x.frame)) x.mem x.world).bytes)
    (hr : OReturns costModel D P I oracle g f h w o clk) : HKeep D P.mem h o.bytes := by
  obtain ⟨n, s, hrun, -, hmem, -, -⟩ := hr
  rw [← hmem]
  exact orun_keep hext n himp hrun

end Millipede.Comp.X64
