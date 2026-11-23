import Millipede.Flow.Label

/-!
# Noninterference of the flow judgment

An observer at label `o` sees, of a value, every part whose label is at most `o` (`RL.Agree`), and
of a world, whether the program has exited and each event whose sink is at most `o`, with its
result and the bytes it wrote where their labels are at most `o` (`WAgree`). Two oracles agree for
the observer when they give answers that agree on what the observer sees to calls the observer
sees after histories that agree for the observer (`OAgree`).

`Flows.sound` is the noninterference theorem. For a term with a derivation of `Flows pol cap D pc Λ e
r`, two runs from environments and worlds that agree for the observer, under oracles that agree
for the observer, either receive different values from an endorser at the same position of their
endorse logs, or have equal endorse logs and produce results that agree under `r` and worlds that
agree for the observer. `Flows.confined` says that a term whose context label the observer does
not see adds nothing the observer sees and calls no endorser. `Program.flow_sound` extends the
theorem to every step of a program.

The theorem covers the result, the extern events and the exit of a run. Every Core term
terminates, so a run cannot leak by failing to terminate. It says nothing about the time a run
takes or the memory it touches.
-/

namespace Millipede.Flow

variable {L : Type} [Lat L] {T : Ty} (D : Decomp T) (o : L)

/-- Two values agree for the observer at `o` under the label `r`. -/
def RL.Agree : {t : Ty} → RL L T t → t.carrier → t.carrier → Prop
  | _, .whole ℓ, x, y => lo o ℓ → x = y
  | _, .parts ℓs, x, y => ∀ (i : Nat) (ℓ : L) (u : Ty) (l : Lens T u), ℓs[i]? = some ℓ →
      D[i]? = some ⟨u, l⟩ → lo o ℓ → l.get x = l.get y
  | _, .pair r₁ r₂, x, y => RL.Agree r₁ x.1 y.1 ∧ RL.Agree r₂ x.2 y.2

/-- Two environments agree for the observer at `o` under the labels `Λ`. -/
def EnvAgree : {Γ : List Ty} → LEnv L T Γ → Env Γ → Env Γ → Prop
  | _, .nil, _, _ => True
  | _, .cons r Λ, .cons x e₁, .cons y e₂ => RL.Agree D o r x y ∧ EnvAgree Λ e₁ e₂

variable {D o}

theorem RL.Agree.refl {t : Ty} (r : RL L T t) (x : t.carrier) : RL.Agree D o r x x := by
  induction r with
  | whole => intro; rfl
  | parts => intro _ _ _ _ _ _ _; rfl
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁ _, ih₂ _⟩

theorem partsLe_get {ℓs ℓs' : List L} (h : partsLe ℓs ℓs' = true) {i : Nat} {b : L}
    (hb : ℓs'[i]? = some b) : ∃ a, ℓs[i]? = some a ∧ Lat.le a b = true := by
  induction ℓs generalizing ℓs' i with
  | nil => cases ℓs' <;> simp_all [partsLe]
  | cons a as ih =>
    cases ℓs' with
    | nil => simp [partsLe] at h
    | cons b' bs =>
      simp only [partsLe, Bool.and_eq_true] at h
      cases i with
      | zero => simp_all
      | succ i => exact ih h.2 (by simpa using hb)

theorem RL.Le.agree {t : Ty} {r r' : RL L T t} (h : RL.Le r r') {x y : t.carrier}
    (hxy : RL.Agree D o r x y) : RL.Agree D o r' x y := by
  induction h with
  | whole hab => exact fun hb => hxy (lo_of_le hab hb)
  | parts hle =>
    intro i ℓ u l hi hd hl
    obtain ⟨a, ha, hab⟩ := partsLe_get hle hi
    exact hxy i a u l ha hd (lo_of_le hab hl)
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁ hxy.1, ih₂ hxy.2⟩
  | wholeParts hall =>
    intro i ℓ u l hi _ hl
    have : Lat.le _ ℓ = true := List.all_eq_true.mp hall ℓ (List.mem_of_getElem? hi)
    rw [hxy (lo_of_le this hl)]
  | wholePair _ _ ih₁ ih₂ => exact ⟨ih₁ fun h => by rw [hxy h], ih₂ fun h => by rw [hxy h]⟩
  | pairWhole _ _ ih₁ ih₂ =>
    intro h
    exact Prod.ext (ih₁ hxy.1 h) (ih₂ hxy.2 h)

/-- Values whose label lies above a label the observer does not see agree for the observer. -/
theorem RL.Le.high {t : Ty} {ℓ : L} {r : RL L T t} (h : RL.Le (.whole ℓ) r) (hℓ : ¬ lo o ℓ)
    (x y : t.carrier) : RL.Agree D o r x y :=
  h.agree (fun hl => absurd hl hℓ)

theorem EnvAgree.cons {Γ : List Ty} {t : Ty} {r : RL L T t} {Λ : LEnv L T Γ} {x y : t.carrier}
    {e₁ e₂ : Env Γ} (h : RL.Agree D o r x y) (h' : EnvAgree D o Λ e₁ e₂) :
    EnvAgree D o (.cons r Λ) (.cons x e₁) (.cons y e₂) := ⟨h, h'⟩

theorem EnvAgree.get {Γ : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂)
    {t : Ty} (m : Mem t Γ) : RL.Agree D o (Λ.get m) (e₁.get m) (e₂.get m) := by
  induction m with
  | here => cases Λ; cases e₁; cases e₂; exact h.1
  | there m ih => cases Λ; cases e₁; cases e₂; exact ih h.2

theorem EnvAgree.set {Γ : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂)
    {t : Ty} (m : Mem t Γ) {r : RL L T t} {v₁ v₂ : t.carrier} (hv : RL.Agree D o r v₁ v₂) :
    EnvAgree D o (Λ.set m r) (e₁.set m v₁) (e₂.set m v₂) := by
  induction m with
  | here => cases Λ; cases e₁; cases e₂; exact ⟨hv, h.2⟩
  | there m ih => cases Λ; cases e₁; cases e₂; exact ⟨h.1, ih h.2⟩

theorem ALab.agree {Γ : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂)
    {t : Ty} {a : Atom Γ t} {r : RL L T t} (ha : ALab Λ a r) :
    RL.Agree D o r (a.denote e₁) (a.denote e₂) := by
  induction ha with
  | var m => exact h.get m
  | lit v => exact RL.Agree.refl _ _
  | sub _ hle ih => exact hle.agree ih

theorem ALab.eq {Γ : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂)
    {t : Ty} {a : Atom Γ t} {ℓ : L} (ha : ALab Λ a (.whole ℓ)) (hl : lo o ℓ) :
    a.denote e₁ = a.denote e₂ :=
  ha.agree h hl

theorem ArgsEnv.agree {Γ ps : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ}
    (h : EnvAgree D o Λ e₁ e₂) {args : Args Γ ps} {Λ' : LEnv L T ps} (ha : ArgsEnv Λ args Λ') :
    EnvAgree D o Λ' (args.denote e₁) (args.denote e₂) := by
  induction ha with
  | nil => trivial
  | cons ha _ ih => exact ⟨ha.agree h, ih⟩

theorem ArgsLe.eq {Γ ps : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ}
    (h : EnvAgree D o Λ e₁ e₂) {args : Args Γ ps} {ℓ : L} (ha : ArgsLe Λ args ℓ) (hl : lo o ℓ) :
    args.denote e₁ = args.denote e₂ := by
  induction ha with
  | nil => rfl
  | cons ha _ ih => simp only [Args.denote, ha.eq h hl, ih hl]

theorem LEnv.toRL_agree {ps : List Ty} {Λ : LEnv L T ps} {v₁ v₂ : Env ps}
    (h : EnvAgree D o Λ v₁ v₂) :
    RL.Agree D o Λ.toRL (Flat.tupBuild ps v₁) (Flat.tupBuild ps v₂) := by
  induction Λ with
  | nil => cases v₁; cases v₂; intro; rfl
  | cons r Λ ih => cases v₁; cases v₂; exact ⟨h.1, ih h.2⟩


theorem PRead.agree {Γ : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂)
    {t : Ty} {p : Place Γ t} {r : RL L T t} (hp : PRead D Λ p r) :
    RL.Agree D o r (p.get e₁) (p.get e₂) := by
  induction hp with
  | var m => exact h.get m
  | part m l hm hi hd =>
    have := h.get m
    rw [hm] at this
    exact this _ _ _ l hi hd
  | field l _ ih => intro hl; simp only [Place.get, ih hl]
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | index _ hi ih => intro hl; simp only [Place.get, ih hl, hi.eq h hl]
  | slot _ hi ih => intro hl; simp only [Place.get, ih hl, hi.eq h hl]
  | range _ hlo hlen ih => intro hl; simp only [Place.get, ih hl, hlo.eq h hl, hlen.eq h hl]
  | pair2 _ hi hj ih => intro hl; simp only [Place.get, ih hl, hi.eq h hl, hj.eq h hl]
  | rangeS hm hlo hlen =>
    intro hl; have := hm.eq h hl; simp only [Atom.denote] at this
    simp only [Place.get, this, hlo.eq h hl, hlen.eq h hl]
  | pair2S hm hi hj =>
    intro hl; have := hm.eq h hl; simp only [Atom.denote] at this
    simp only [Place.get, this, hi.eq h hl, hj.eq h hl]
  | sub _ hle ih => exact hle.agree ih

theorem PCheck.eq {Γ : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂)
    {t : Ty} {p : Place Γ t} {ℓ : L} (hp : PCheck D Λ p ℓ) (hl : lo o ℓ) :
    p.check e₁ = p.check e₂ := by
  induction hp with
  | var => rfl
  | field _ _ ih => exact ih hl
  | index _ hi ih => simp only [Place.check, ih hl, hi.eq h hl]
  | slot _ hr hi ih => simp only [Place.check, ih hl, hi.eq h hl, (hr.agree h) hl]
  | range _ hlo hlen ih => simp only [Place.check, ih hl, hlo.eq h hl, hlen.eq h hl]
  | pair2 _ hi hj ih => simp only [Place.check, ih hl, hi.eq h hl, hj.eq h hl]
  | rangeS hm hlo hlen =>
    have := hm.eq h hl; simp only [Atom.denote] at this
    simp only [Place.check, this, hlo.eq h hl, hlen.eq h hl]
  | pair2S hm hi hj =>
    have := hm.eq h hl; simp only [Atom.denote] at this
    simp only [Place.check, this, hi.eq h hl, hj.eq h hl]

theorem Lawful.getset {D : Decomp T} (hD : Lawful D) {i : Nat} {u : Ty} {l : Lens T u}
    (hd : D[i]? = some ⟨u, l⟩) (x : T.carrier) (v : u.carrier) : l.get (l.set x v) = v :=
  hD.1 ⟨u, l⟩ (List.mem_of_getElem? hd) x v

theorem Lawful.sep {D : Decomp T} (hD : Lawful D) {i j : Nat} {u v : Ty} {l : Lens T u}
    {l' : Lens T v} (hd : D[i]? = some ⟨u, l⟩) (hd' : D[j]? = some ⟨v, l'⟩) (hij : i ≠ j)
    (x : T.carrier) (a : u.carrier) : l'.get (l.set x a) = l'.get x := by
  have hp := hD.2
  rw [List.pairwise_iff_getElem] at hp
  obtain ⟨hi, hdi⟩ := List.getElem?_eq_some_iff.mp hd
  obtain ⟨hj, hdj⟩ := List.getElem?_eq_some_iff.mp hd'
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := (hp i j hi hj h).1; rw [hdi, hdj] at this; exact this x a
  · have := (hp j i hj hi h).2; rw [hdi, hdj] at this; exact this x a

theorem PWrite.agree (hD : Lawful D) {Γ : List Ty} {Λ Λ' : LEnv L T Γ} {t : Ty} {p : Place Γ t}
    {r : RL L T t} (hp : PWrite D Λ p r Λ') : ∀ {e₁ e₂ : Env Γ}, EnvAgree D o Λ e₁ e₂ →
    ∀ {v₁ v₂ : t.carrier}, RL.Agree D o r v₁ v₂ →
      EnvAgree D o Λ' (p.set e₁ v₁) (p.set e₂ v₂) := by
  induction hp <;> intro e₁ e₂ h v₁ v₂ hv
  case var m _ => exact h.set m hv
  case part u m l ℓs i ℓ hm hd =>
    refine h.set m ?_
    have hold := h.get m
    rw [hm] at hold
    intro j ℓj u' l' hj hd' hl
    by_cases hij : i = j
    · subst hij
      rw [hd] at hd'
      cases hd'
      rw [hD.getset hd, hD.getset hd]
      by_cases hlt : i < ℓs.length
      · rw [List.getElem?_set_self hlt] at hj
        cases hj
        exact hv hl
      · rw [List.set_eq_of_length_le (by omega), List.getElem?_eq_none (by omega)] at hj
        cases hj
    · rw [hD.sep hd hd' hij, hD.sep hd hd' hij]
      rw [List.getElem?_set_ne hij] at hj
      exact hold j ℓj u' l' hj hd' hl
  case field hr _ ih =>
    exact ih h fun hl => by simp only [hr.agree h hl, hv hl]
  case fst hr _ ih =>
    exact ih h ⟨hv, (hr.agree h).2⟩
  case snd hr _ ih =>
    exact ih h ⟨(hr.agree h).1, hv⟩
  case index hr hi _ ih =>
    exact ih h fun hl => by simp only [hr.agree h hl, hv hl, hi.eq h hl]
  case slot hr hi _ ih =>
    exact ih h fun hl => by simp only [hr.agree h hl, hv hl, hi.eq h hl]
  case range hr hlo hlen _ ih =>
    exact ih h fun hl => by simp only [hr.agree h hl, hv hl, hlo.eq h hl, hlen.eq h hl]
  case pair2 hr hi hj _ ih =>
    exact ih h fun hl => by simp only [hr.agree h hl, hv hl, hi.eq h hl, hj.eq h hl]
  case rangeS hm hlo hlen =>
    refine h.set _ fun hl => ?_
    have := hm.eq h hl; simp only [Atom.denote] at this
    simp only [this, hv hl, hlo.eq h hl, hlen.eq h hl]
  case pair2S hm hi hj =>
    refine h.set _ fun hl => ?_
    have := hm.eq h hl; simp only [Atom.denote] at this
    simp only [this, hv hl, hi.eq h hl, hj.eq h hl]
  case sub hle _ ih => exact ih h (hle.agree hv)

theorem RArgsEnv.agree {Γ ps os : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ}
    (h : EnvAgree D o Λ e₁ e₂) {args : RArgs Γ ps os} {Λ' : LEnv L T ps}
    (ha : RArgsEnv D Λ args Λ') : EnvAgree D o Λ' (args.denote e₁) (args.denote e₂) := by
  induction ha with
  | nil => trivial
  | own ha _ ih => exact ⟨ha.agree h, ih⟩
  | shr hp _ ih => exact ⟨hp.agree h, ih⟩
  | «mut» hp _ ih => exact ⟨hp.agree h, ih⟩

theorem RArgsWB.agree (hD : Lawful D) {Γ ps os : List Ty} {Λ Λ' : LEnv L T Γ}
    {args : RArgs Γ ps os} {r : RL L T (Ty.tup os)} (hw : RArgsWB D Λ args r Λ')
    {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂) {v₁ v₂ : (Ty.tup os).carrier}
    (hv : RL.Agree D o r v₁ v₂) :
    EnvAgree D o Λ' (args.writeBack e₁ v₁) (args.writeBack e₂ v₂) := by
  induction hw generalizing e₁ e₂ with
  | nil => exact h
  | own _ ih => exact ih h hv
  | shr _ ih => exact ih h hv
  | «mut» hp _ ih => exact ih (hp.agree hD h hv.1) hv.2
  | sub hle _ ih => exact ih h (hle.agree hv)

theorem EIn.parts_eq {Γ : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂)
    {ℓ : L} (hl : lo o ℓ) {ps : List ExtParam} {as : EArgs Γ ps} (ha : EIn D Λ as ℓ) :
    as.words e₁ = as.words e₂ ∧ as.bytesIn e₁ = as.bytesIn e₂ ∧ as.outCaps e₁ = as.outCaps e₂ := by
  induction ha with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | word hw _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hl
    simp only [EArgs.words, EArgs.bytesIn, EArgs.outCaps, hw.eq h hl, h1, h2, h3, and_self]
  | bufConst _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hl
    simp only [EArgs.words, EArgs.bytesIn, EArgs.outCaps, Buf.denote, h1, h2, h3, and_self]
  | bufSlice hp hlo hlen _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hl
    simp only [EArgs.words, EArgs.bytesIn, EArgs.outCaps, Buf.denote, h1, h2, h3,
      (hp.agree h) hl, hlo.eq h hl, hlen.eq h hl, and_self]
  | bufOut _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hl
    simp only [EArgs.words, EArgs.bytesIn, EArgs.outCaps, h1, h2, h3, and_self]
  | sliceOut hc _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hl
    simp only [EArgs.words, EArgs.bytesIn, EArgs.outCaps, h1, h2, h3, hc.eq h hl, and_self]

theorem EIn.call_eq {Γ : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ} (h : EnvAgree D o Λ e₁ e₂)
    {sig : ExtSig} {args : EArgs Γ sig.params} {ℓ : L} (ha : EIn D Λ args ℓ) (hl : lo o ℓ) :
    sig.call args e₁ = sig.call args e₂ := by
  obtain ⟨h1, h2, h3⟩ := EIn.parts_eq h hl ha
  simp only [ExtSig.call, h1, h2, h3]

theorem EFill.agree (hD : Lawful D) {Γ : List Ty} {Λ₀ Λ Λ' : LEnv L T Γ} {ps : List ExtParam}
    {args : EArgs Γ ps} {ℓ : L} (hf : EFill D Λ₀ args ℓ Λ Λ') {e₁ e₂ : Env Γ}
    (h₀ : EnvAgree D o Λ₀ e₁ e₂) {f₁ f₂ : Env Γ} (h : EnvAgree D o Λ f₁ f₂)
    {b₁ b₂ : List (List UInt8)} (hb : lo o ℓ → b₁ = b₂) :
    EnvAgree D o Λ' (args.fill e₁ f₁ b₁) (args.fill e₂ f₂ b₂) := by
  induction hf generalizing f₁ f₂ b₁ b₂ with
  | nil => exact h
  | word _ ih => exact ih h hb
  | bufIn _ ih => exact ih h hb
  | bufOut _ ih => exact ih h fun hl => by rw [hb hl]
  | sliceOut hr hlo hle hw _ ih =>
    refine ih (hw.agree hD h fun hl => ?_) fun hl => by rw [hb hl]
    simp only [(hr.agree h) hl, hlo.eq h₀ hl, hb (lo_of_le hle hl)]

theorem CarryRead.agree {Γ ts : List Ty} {Λ : LEnv L T Γ} {e₁ e₂ : Env Γ}
    (h : EnvAgree D o Λ e₁ e₂) {cs : Carry Γ ts} {r : RL L T (Ty.tup ts)}
    (hc : CarryRead Λ cs r) : RL.Agree D o r (cs.get e₁) (cs.get e₂) := by
  induction hc with
  | nil => intro; rfl
  | cons m _ ih => exact ⟨h.get m, ih⟩
  | sub _ hle ih => exact hle.agree ih

theorem CarryWB.agree {Γ ts : List Ty} {Λ Λ' : LEnv L T Γ} {cs : Carry Γ ts}
    {r : RL L T (Ty.tup ts)} (hc : CarryWB Λ cs r Λ') {e₁ e₂ : Env Γ}
    (h : EnvAgree D o Λ e₁ e₂) {v₁ v₂ : (Ty.tup ts).carrier} (hv : RL.Agree D o r v₁ v₂) :
    EnvAgree D o Λ' (cs.set e₁ v₁) (cs.set e₂ v₂) := by
  induction hc generalizing e₁ e₂ with
  | nil => exact h
  | cons m _ ih => exact ih (h.set m hv.1) hv.2
  | sub hle _ ih => exact ih h (hle.agree hv)


/-! ## Worlds and oracles -/

variable (o) (pol : Policy L)

/-- What the observer at `o` sees of an event: nothing when its sink is above `o`, and otherwise
its symbol, arguments and input bytes, with its result and the bytes it wrote where their labels
are at most `o`. -/
def Event.view (ev : Event) :
    Option (String × List UInt64 × List (List UInt8) × Option UInt64 × Option (List (List UInt8))) :=
  if Lat.le (pol.ext ev.sym).sink o = true then
    some (ev.sym, ev.args, ev.bytesIn,
      if Lat.le (pol.ext ev.sym).result o = true then some ev.result else none,
      if Lat.le (pol.ext ev.sym).out o = true then some ev.bytesOut else none)
  else none

/-- Two worlds agree for the observer at `o`: both or neither have exited, and the events the
observer sees are the same. -/
def WAgree (w₁ w₂ : World) : Prop :=
  w₁.halted = w₂.halted ∧
    w₁.events.filterMap (Event.view o pol) = w₂.events.filterMap (Event.view o pol)

/-- Two oracles agree for the observer at `o`: after histories that agree for the observer, they
answer a call that the observer sees with results and written bytes that agree where the observer
sees them. -/
def OAgree (ω₁ ω₂ : Oracle) : Prop :=
  ∀ (h₁ h₂ : List Event) (c : Call),
    h₁.filterMap (Event.view o pol) = h₂.filterMap (Event.view o pol) →
    lo o (pol.ext c.sym).sink →
    (lo o (pol.ext c.sym).result → (ω₁.answer h₁ c).result = (ω₂.answer h₂ c).result) ∧
    (lo o (pol.ext c.sym).out →
      fitOut c.outCaps (ω₁.answer h₁ c).bytesOut = fitOut c.outCaps (ω₂.answer h₂ c).bytesOut)

variable {o pol} {cap : Option L}

theorem WAgree.refl (w : World) : WAgree o pol w w := ⟨rfl, rfl⟩

theorem WAgree.symm {w₁ w₂ : World} (h : WAgree o pol w₁ w₂) : WAgree o pol w₂ w₁ :=
  ⟨h.1.symm, h.2.symm⟩

theorem WAgree.trans {w₁ w₂ w₃ : World} (h : WAgree o pol w₁ w₂) (h' : WAgree o pol w₂ w₃) :
    WAgree o pol w₁ w₃ :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Event.view_none {ev : Event} (h : ¬ lo o (pol.ext ev.sym).sink) :
    Event.view o pol ev = none := by
  simp only [Event.view, lo] at *; simp [h]

theorem World.ask_halted' (ω : Oracle) (c : Call) (nr : Bool) {w : World} (h : w.halted = true) :
    w.ask ω c nr = (⟨0, []⟩, w) := by
  simp [World.ask, h]

theorem World.ask_live (ω : Oracle) (c : Call) {w : World} (h : w.halted = false) :
    w.ask ω c false = (ω.answer w.events c, ⟨w.events ++ [c.event (ω.answer w.events c)], false⟩) := by
  simp [World.ask, h]

theorem World.ask_nr (ω : Oracle) (c : Call) {w : World} (h : w.halted = false) :
    w.ask ω c true = (⟨0, []⟩, ⟨w.events ++ [c.event ⟨0, []⟩], true⟩) := by
  simp [World.ask, h]

theorem filterMap_snoc {α β : Type} (f : α → Option β) (l : List α) (a : α) :
    (l ++ [a]).filterMap f = l.filterMap f ++ (f a).toList := by
  rw [List.filterMap_append]; simp only [List.filterMap_cons, List.filterMap_nil]
  cases f a <;> rfl

/-- A call that the observer sees, made in two worlds that agree for the observer under oracles
that agree for the observer, leaves worlds that agree and gives answers that agree where the
observer sees them. -/
theorem ask_agree {ω₁ ω₂ : Oracle} (hω : OAgree o pol ω₁ ω₂) {w₁ w₂ : World}
    (hw : WAgree o pol w₁ w₂) (c : Call) (nr : Bool) (hs : lo o (pol.ext c.sym).sink) :
    WAgree o pol (w₁.ask ω₁ c nr).2 (w₂.ask ω₂ c nr).2 ∧
    (lo o (pol.ext c.sym).result → (w₁.ask ω₁ c nr).1.result = (w₂.ask ω₂ c nr).1.result) ∧
    (lo o (pol.ext c.sym).out → fitOut c.outCaps (w₁.ask ω₁ c nr).1.bytesOut =
      fitOut c.outCaps (w₂.ask ω₂ c nr).1.bytesOut) := by
  obtain ⟨hh, hv⟩ := hw
  cases h2 : w₂.halted
  · have h1 : w₁.halted = false := hh.trans h2
    cases nr
    · rw [World.ask_live _ _ h1, World.ask_live _ _ h2]
      obtain ⟨hr, ho⟩ := hω w₁.events w₂.events c hv hs
      refine ⟨⟨rfl, ?_⟩, hr, ho⟩
      have hev : Event.view o pol (c.event (ω₁.answer w₁.events c)) =
          Event.view o pol (c.event (ω₂.answer w₂.events c)) := by
        simp only [lo] at hs hr ho
        simp only [Event.view, Call.event, hs, ↓reduceIte]
        by_cases h3 : Lat.le (pol.ext c.sym).result o = true <;>
          by_cases h4 : Lat.le (pol.ext c.sym).out o = true <;> simp_all
      simp only [filterMap_snoc, hv, hev]
    · rw [World.ask_nr _ _ h1, World.ask_nr _ _ h2]
      exact ⟨⟨rfl, by simp only [filterMap_snoc, hv]⟩, fun _ => rfl, fun _ => rfl⟩
  · rw [World.ask_halted' _ _ _ (hh.trans h2), World.ask_halted' _ _ _ h2]
    exact ⟨⟨hh, hv⟩, fun _ => rfl, fun _ => rfl⟩

/-- Calls with one symbol whose sink the observer does not see, made in two worlds that agree for
the observer, leave worlds that agree for the observer. -/
theorem ask_agree_high {ω₁ ω₂ : Oracle} {w₁ w₂ : World} (hw : WAgree o pol w₁ w₂) {c₁ c₂ : Call}
    (hsym : c₁.sym = c₂.sym) (nr : Bool) (hs : ¬ lo o (pol.ext c₁.sym).sink) :
    WAgree o pol (w₁.ask ω₁ c₁ nr).2 (w₂.ask ω₂ c₂ nr).2 := by
  obtain ⟨hh, hv⟩ := hw
  have n₁ : ∀ r, Event.view o pol (c₁.event r) = none := fun r => Event.view_none hs
  have n₂ : ∀ r, Event.view o pol (c₂.event r) = none := fun r =>
    Event.view_none (ev := c₂.event r) (by simpa [Call.event, ← hsym] using hs)
  cases h2 : w₂.halted
  · have h1 : w₁.halted = false := hh.trans h2
    cases nr
    · rw [World.ask_live _ _ h1, World.ask_live _ _ h2]
      exact ⟨rfl, by simp only [filterMap_snoc, hv, n₁, n₂]⟩
    · rw [World.ask_nr _ _ h1, World.ask_nr _ _ h2]
      exact ⟨rfl, by simp only [filterMap_snoc, hv, n₁, n₂]⟩
  · rw [World.ask_halted' _ _ _ (hh.trans h2), World.ask_halted' _ _ _ h2]
    exact ⟨hh, hv⟩

/-- A call whose sink the observer does not see, and which does not halt, adds nothing that the
observer sees. -/
theorem ask_confined (ω : Oracle) (w : World) (c : Call) (hs : ¬ lo o (pol.ext c.sym).sink) :
    WAgree o pol w (w.ask ω c false).2 := by
  have n : ∀ r, Event.view o pol (c.event r) = none := fun r => Event.view_none hs
  cases h : w.halted
  · rw [World.ask_live _ _ h]
    exact ⟨h, by simp only [filterMap_snoc, n, Option.toList_none, List.append_nil]⟩
  · rw [World.ask_halted' _ _ _ h]; exact WAgree.refl _

theorem World.call_fst_eq (ω : Oracle) (c : Call) (nr : Bool) (w : World) :
    (w.call ω c nr).1 = if w.halted || nr then 0 else c.value (w.ask ω c nr).1 := by
  unfold World.call World.ask
  cases w.halted <;> cases nr <;> rfl

theorem Call.value_congr (c : Call) {r₁ r₂ : Reply} (hr : r₁.result = r₂.result)
    (hb : fitOut c.outCaps r₁.bytesOut = fitOut c.outCaps r₂.bytesOut) :
    c.value r₁ = c.value r₂ := by
  unfold Call.value
  split
  · rename_i h; rw [h] at hb; rw [hr, hb]
  · exact hr

/-! ## Endorse logs of two runs -/

/-- Two endorse logs diverge when, after a common prefix, they hold different values at the same
position. -/
def Diverged (l₁ l₂ : List Entry) : Prop :=
  ∃ p a b r₁ r₂, a ≠ b ∧ l₁ = p ++ a :: r₁ ∧ l₂ = p ++ b :: r₂

/-- The outcome of two runs: their endorse logs diverge, or they are equal and `P` holds. -/
def Outcome (l₁ l₂ : List Entry) (P : Prop) : Prop := Diverged l₁ l₂ ∨ (l₁ = l₂ ∧ P)

theorem Diverged.ne {l₁ l₂ : List Entry} (h : Diverged l₁ l₂) : l₁ ≠ l₂ := by
  obtain ⟨p, a, b, r₁, r₂, hab, rfl, rfl⟩ := h
  intro he
  exact hab (List.cons.inj (List.append_cancel_left he)).1

theorem Diverged.append {l₁ l₂ : List Entry} (h : Diverged l₁ l₂) (m₁ m₂ : List Entry) :
    Diverged (l₁ ++ m₁) (l₂ ++ m₂) := by
  obtain ⟨p, a, b, r₁, r₂, hab, rfl, rfl⟩ := h
  exact ⟨p, a, b, r₁ ++ m₁, r₂ ++ m₂, hab, by simp, by simp⟩

theorem Diverged.prepend {l₁ l₂ : List Entry} (h : Diverged l₁ l₂) (m : List Entry) :
    Diverged (m ++ l₁) (m ++ l₂) := by
  obtain ⟨p, a, b, r₁, r₂, hab, rfl, rfl⟩ := h
  exact ⟨m ++ p, a, b, r₁, r₂, hab, by simp, by simp⟩

theorem Outcome.of {P : Prop} (l : List Entry) (h : P) : Outcome l l P := .inr ⟨rfl, h⟩

theorem Outcome.mono {l₁ l₂ : List Entry} {P Q : Prop} (h : Outcome l₁ l₂ P) (hq : P → Q) :
    Outcome l₁ l₂ Q :=
  h.imp id fun ⟨he, hp⟩ => ⟨he, hq hp⟩

theorem Outcome.bind {l₁ l₂ m₁ m₂ : List Entry} {P Q : Prop} (h : Outcome l₁ l₂ P)
    (k : P → Outcome m₁ m₂ Q) : Outcome (l₁ ++ m₁) (l₂ ++ m₂) Q := by
  rcases h with hd | ⟨rfl, hp⟩
  · exact .inl (hd.append _ _)
  · rcases k hp with hd | ⟨rfl, hq⟩
    · exact .inl (hd.prepend _)
    · exact .inr ⟨rfl, hq⟩

/-- Two entries are equal or the one-entry logs diverge. -/
theorem Outcome.entry (x y : Entry) : Outcome [x] [y] (x = y) := by
  by_cases h : x = y
  · subst h; exact .of _ rfl
  · exact .inl ⟨[], x, y, [], [], h, rfl, rfl⟩

omit [Lat L] in
theorem lookup_none' {name : String} :
    ∀ {l : List (String × L)}, l.lookup name = none → (l.map (·.1)).contains name = false
  | [], _ => rfl
  | (k, v) :: l, h => by
    rw [List.lookup_cons] at h
    cases hk : name == k
    · rw [hk] at h
      have := lookup_none' h
      simp only [List.map_cons, List.contains_cons, this, Bool.or_false]
      exact hk
    · rw [hk] at h; cases h

omit [Lat L] in
theorem lookup_some' {name : String} {ℓ : L} :
    ∀ {l : List (String × L)}, l.lookup name = some ℓ → (l.map (·.1)).contains name = true
  | [], h => by cases h
  | (k, v) :: l, h => by
    rw [List.lookup_cons] at h
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_true]
    cases hk : name == k
    · rw [hk] at h; exact .inr (lookup_some' h)
    · exact .inl rfl

omit [Lat L] in
theorem lookup_none {pol : Policy L} {name : String} (h : pol.endorse.lookup name = none) :
    pol.endorsers.contains name = false := lookup_none' h

omit [Lat L] in
theorem lookup_some {pol : Policy L} {name : String} {ℓ : L}
    (h : pol.endorse.lookup name = some ℓ) : pol.endorsers.contains name = true := lookup_some' h

/-! ## Confinement -/

theorem loop_confined {σ : Type} (cond : UInt64 → σ → World → Bool × World)
    (body : UInt64 → σ → World → σ × World) (cl bl : UInt64 → σ → World → List Entry)
    (hc : ∀ i a w, WAgree o pol w (cond i a w).2 ∧ cl i a w = [])
    (hb : ∀ i a w, WAgree o pol w (body i a w).2 ∧ bl i a w = []) :
    ∀ n i a w, WAgree o pol w (loopDenote cond body n i a w).2 ∧
      loopLog cond body cl bl n i a w = [] := by
  intro n
  induction n with
  | zero => intro i a w; exact ⟨WAgree.refl _, rfl⟩
  | succ n ih =>
    intro i a w
    simp only [loopDenote, loopLog]
    obtain ⟨hc1, hc2⟩ := hc (UInt64.ofNat i) a w
    cases hcv : (cond (UInt64.ofNat i) a w).1
    · exact ⟨hc1, by simp [hc2]⟩
    · obtain ⟨hb1, hb2⟩ := hb (UInt64.ofNat i) a (cond (UInt64.ofNat i) a w).2
      obtain ⟨hi1, hi2⟩ := ih (i + 1) (body (UInt64.ofNat i) a (cond (UInt64.ofNat i) a w).2).1
        (body (UInt64.ofNat i) a (cond (UInt64.ofNat i) a w).2).2
      exact ⟨hc1.trans (hb1.trans hi1), by simp [hc2, hb2, hi2]⟩

theorem not_lo_join {pc ℓ : L} (h : ¬ lo o pc) : ¬ lo o (Lat.join pc ℓ) :=
  fun h' => h (lo_join.mp h').1

theorem not_lo_join_r {pc ℓ : L} (h : ¬ lo o ℓ) : ¬ lo o (Lat.join pc ℓ) :=
  fun h' => h (lo_join.mp h').2

theorem not_lo_of_bot {pc : L} (h : ¬ lo o pc) (hb : Lat.le pc Lat.bot = true) : False :=
  h (lo_of_le hb (lo_bot o))

/-- A term whose context label the observer does not see adds nothing to the world that the
observer sees, does not exit, and calls no endorser. -/
theorem Flows.confined {Γ : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {e : Exp Γ t}
    {r : RL L T t} (h : Flows pol cap D pc Λ e r) (hpc : ¬ lo o pc) :
    ∀ (ω : Oracle) (env : Env Γ) (w : World),
      WAgree o pol w (e.denote ω env w).2 ∧ e.elog pol.endorsers ω env w = [] := by
  induction h with
  | atom | prim | ok | err | mk | mkTup | mkPair | read | guard =>
    intro ω env w; exact ⟨WAgree.refl _, rfl⟩
  | let_ _ _ ih₁ ih₂ =>
    intro ω env w
    obtain ⟨h1, h2⟩ := ih₁ hpc ω env w
    obtain ⟨h3, h4⟩ := ih₂ hpc ω (.cons (Exp.denote ω _ env w).1 env) (Exp.denote ω _ env w).2
    exact ⟨h1.trans h3, by simp [Exp.elog, h2, h4]⟩
  | @ite _ _ _ _ c _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro ω env w
    cases hc : c.denote env <;> simp only [Exp.denote, Exp.elog, hc]
    · exact ih₂ (not_lo_join hpc) ω env w
    · exact ih₁ (not_lo_join hpc) ω env w
  | call hn _ _ ih =>
    intro ω env w
    obtain ⟨h1, h2⟩ := ih hpc ω _ w
    exact ⟨h1, by simp only [Exp.elog, h2, lookup_none hn, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]⟩
  | callE _ hb => exact absurd (not_lo_of_bot hpc hb) id
  | match_ _ _ _ _ _ ih₁ ih₂ =>
    intro ω env w
    simp only [Exp.denote, Exp.elog]
    split <;> rename_i h <;> simp only [h, Except.elim_error, Except.elim_ok]
    · exact ih₁ (not_lo_join hpc) ω _ w
    · exact ih₂ (not_lo_join hpc) ω _ w
  | case _ _ _ _ _ ih₁ ih₂ =>
    intro ω env w
    simp only [Exp.denote, Exp.elog]
    split <;> rename_i h <;> simp only [h, Sum.elim_inl, Sum.elim_inr]
    · exact ih₁ (not_lo_join hpc) ω _ w
    · exact ih₂ (not_lo_join hpc) ω _ w
  | @ext _ _ _ sig _ _ _ _ hs hnr =>
    intro ω env w
    have hsink : ¬ lo o (pol.ext sig.sym).sink := fun h => hpc (lo_of_le hs h)
    have hn : sig.noreturn = false := by
      cases h : sig.noreturn
      · rfl
      · exact absurd (not_lo_of_bot hpc (hnr h)) id
    refine ⟨?_, rfl⟩
    simp only [Exp.denote]
    rw [← World.ask_snd, hn]
    exact ask_confined ω w _ hsink
  | @extMut _ _ _ _ _ sig _ _ _ _ _ _ hs hnr _ _ ih =>
    intro ω env w
    have hsink : ¬ lo o (pol.ext sig.sym).sink := fun h => hpc (lo_of_le hs h)
    have hn : sig.noreturn = false := by
      cases h : sig.noreturn
      · rfl
      · exact absurd (not_lo_of_bot hpc (hnr h)) id
    simp only [Exp.denote, Exp.elog]
    obtain ⟨h1, h2⟩ := ih hpc ω _ (w.ask ω (sig.call _ env) sig.noreturn).2
    rw [hn] at h1 h2 ⊢
    exact ⟨(ask_confined ω w _ hsink).trans h1, h2⟩
  | assign _ _ _ ih => intro ω env w; exact ih hpc ω _ w
  | put _ _ _ _ _ ih => intro ω env w; exact ih hpc ω _ w
  | take _ _ _ _ ih => intro ω env w; exact ih hpc ω _ w
  | borrowShr _ _ _ ih₁ ih₂ =>
    intro ω env w
    obtain ⟨h1, h2⟩ := ih₁ hpc ω _ w
    obtain ⟨h3, h4⟩ := ih₂ hpc ω _ (Exp.denote ω _ _ w).2
    exact ⟨h1.trans h3, by simp [Exp.elog, h2, h4]⟩
  | borrowMut _ _ _ _ ih₁ ih₂ =>
    intro ω env w
    obtain ⟨h1, h2⟩ := ih₁ hpc ω _ w
    obtain ⟨h3, h4⟩ := ih₂ hpc ω _ (Exp.denote ω _ _ w).2
    exact ⟨h1.trans h3, by simp [Exp.elog, h2, h4]⟩
  | callRef hn _ _ _ _ ih₁ ih₂ =>
    intro ω env w
    obtain ⟨h1, h2⟩ := ih₁ hpc ω _ w
    obtain ⟨h3, h4⟩ := ih₂ hpc ω _ (Exp.denote ω _ _ w).2
    exact ⟨h1.trans h3, by simp only [Exp.elog, h2, h4, lookup_none hn, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]⟩
  | callRefE _ hb => exact absurd (not_lo_of_bot hpc hb) id
  | loop _ _ _ _ _ _ _ _ _ _ ihc ihb ihk =>
    intro ω env w
    obtain ⟨h1, h2⟩ := loop_confined _ _ _ _
      (fun i a w => ihc (not_lo_join hpc) ω _ w) (fun i a w => ihb (not_lo_join hpc) ω _ w)
      _ 0 _ w
    obtain ⟨h3, h4⟩ := ihk hpc ω _ (loopDenote _ _ _ 0 _ w).2
    exact ⟨h1.trans h3, by simp only [Exp.elog, h2, h4, List.append_nil]⟩
  | sub _ _ ih => exact ih hpc

/-! ## Noninterference -/

theorem outcome_high {l₁ l₂ : List Entry} {w₁ w₂ w₁' w₂' : World} {P : Prop}
    (h₁ : WAgree o pol w₁ w₁' ∧ l₁ = []) (h₂ : WAgree o pol w₂ w₂' ∧ l₂ = [])
    (hw : WAgree o pol w₁ w₂) (hp : P) : Outcome l₁ l₂ (P ∧ WAgree o pol w₁' w₂') := by
  rw [h₁.2, h₂.2]
  exact .of _ ⟨hp, h₁.1.symm.trans (hw.trans h₂.1)⟩

/-- Two runs of the loop driver, in step while the condition's label is one the observer sees. -/
theorem loop_sound {σ : Type} (R : σ → σ → Prop) {ℓ : L} (hℓ : lo o ℓ)
    (cond₁ cond₂ : UInt64 → σ → World → Bool × World)
    (body₁ body₂ : UInt64 → σ → World → σ × World)
    (cl₁ cl₂ bl₁ bl₂ : UInt64 → σ → World → List Entry)
    (hc : ∀ i a₁ a₂ w₁ w₂, R a₁ a₂ → WAgree o pol w₁ w₂ →
      Outcome (cl₁ i a₁ w₁) (cl₂ i a₂ w₂)
        ((lo o ℓ → (cond₁ i a₁ w₁).1 = (cond₂ i a₂ w₂).1) ∧
          WAgree o pol (cond₁ i a₁ w₁).2 (cond₂ i a₂ w₂).2))
    (hb : ∀ i a₁ a₂ w₁ w₂, R a₁ a₂ → WAgree o pol w₁ w₂ →
      Outcome (bl₁ i a₁ w₁) (bl₂ i a₂ w₂)
        (R (body₁ i a₁ w₁).1 (body₂ i a₂ w₂).1 ∧ WAgree o pol (body₁ i a₁ w₁).2 (body₂ i a₂ w₂).2)) :
    ∀ n i a₁ a₂ w₁ w₂, R a₁ a₂ → WAgree o pol w₁ w₂ →
      Outcome (loopLog cond₁ body₁ cl₁ bl₁ n i a₁ w₁) (loopLog cond₂ body₂ cl₂ bl₂ n i a₂ w₂)
        (R (loopDenote cond₁ body₁ n i a₁ w₁).1 (loopDenote cond₂ body₂ n i a₂ w₂).1 ∧
          WAgree o pol (loopDenote cond₁ body₁ n i a₁ w₁).2 (loopDenote cond₂ body₂ n i a₂ w₂).2) := by
  intro n
  induction n with
  | zero => intro i a₁ a₂ w₁ w₂ hR hw; exact .of _ ⟨hR, hw⟩
  | succ n ih =>
    intro i a₁ a₂ w₁ w₂ hR hw
    simp only [loopDenote, loopLog]
    refine (hc _ _ _ _ _ hR hw).bind fun ⟨hceq, hcw⟩ => ?_
    rw [hceq hℓ]
    cases (cond₂ (UInt64.ofNat i) a₂ w₂).1
    · exact .of _ ⟨hR, hcw⟩
    · exact (hb _ _ _ _ _ hR hcw).bind fun ⟨hbR, hbw⟩ => ih _ _ _ _ _ hbR hbw

/-- Two runs of a loop with a flow derivation, given noninterference of its condition and body,
from environments and worlds that agree for the observer. -/
theorem loop_agree {ω₁ ω₂ : Oracle} (hω : OAgree o pol ω₁ ω₂) {Γ ts : List Ty} {s : Ty} {pc : L}
    {Λ Λi : LEnv L T Γ} {n : Nat} {cs : Carry Γ ts} {init : Atom Γ s}
    {c : Exp (.u64 :: s :: Γ) .bool} {body : Exp (.u64 :: s :: Γ) (.pair s (.tup ts))}
    {ra : RL L T s} {rc0 rc : RL L T (Ty.tup ts)} {ℓ : L}
    (hinit : ALab Λ init ra) (hcr : CarryRead Λ cs rc0) (hle : RL.Le rc0 rc)
    (hcw : CarryWB Λ cs rc Λi)
    (hc : Flows pol cap D (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) c (.whole ℓ))
    (hb : Flows pol cap D (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) body (.pair ra rc))
    (hra : RL.Le (.whole ℓ) ra) (hrc : RL.Le (.whole ℓ) rc)
    (ihc : ∀ {e₁ e₂ : Env (.u64 :: s :: Γ)} {w₁ w₂ : World},
      EnvAgree D o (.cons (.whole Lat.bot) (.cons ra Λi)) e₁ e₂ → WAgree o pol w₁ w₂ →
      Outcome (c.elog pol.endorsers ω₁ e₁ w₁) (c.elog pol.endorsers ω₂ e₂ w₂)
        (RL.Agree D o (.whole ℓ) (c.denote ω₁ e₁ w₁).1 (c.denote ω₂ e₂ w₂).1 ∧
          WAgree o pol (c.denote ω₁ e₁ w₁).2 (c.denote ω₂ e₂ w₂).2))
    (ihb : ∀ {e₁ e₂ : Env (.u64 :: s :: Γ)} {w₁ w₂ : World},
      EnvAgree D o (.cons (.whole Lat.bot) (.cons ra Λi)) e₁ e₂ → WAgree o pol w₁ w₂ →
      Outcome (body.elog pol.endorsers ω₁ e₁ w₁) (body.elog pol.endorsers ω₂ e₂ w₂)
        (RL.Agree D o (.pair ra rc) (body.denote ω₁ e₁ w₁).1 (body.denote ω₂ e₂ w₂).1 ∧
          WAgree o pol (body.denote ω₁ e₁ w₁).2 (body.denote ω₂ e₂ w₂).2))
    {e₁ e₂ : Env Γ} {w₁ w₂ : World} (he : EnvAgree D o Λ e₁ e₂) (hw : WAgree o pol w₁ w₂) :
    Outcome
      (loopLog (fun i st w => c.denote ω₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
        (fun i st w => body.denote ω₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
        (fun i st w => c.elog pol.endorsers ω₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
        (fun i st w => body.elog pol.endorsers ω₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
        n 0 (init.denote e₁, cs.get e₁) w₁)
      (loopLog (fun i st w => c.denote ω₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
        (fun i st w => body.denote ω₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
        (fun i st w => c.elog pol.endorsers ω₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
        (fun i st w => body.elog pol.endorsers ω₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
        n 0 (init.denote e₂, cs.get e₂) w₂)
      (RL.Agree D o (.pair ra rc)
        (loopDenote (fun i st w => c.denote ω₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
          (fun i st w => body.denote ω₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
          n 0 (init.denote e₁, cs.get e₁) w₁).1
        (loopDenote (fun i st w => c.denote ω₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
          (fun i st w => body.denote ω₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
          n 0 (init.denote e₂, cs.get e₂) w₂).1 ∧
      WAgree o pol
        (loopDenote (fun i st w => c.denote ω₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
          (fun i st w => body.denote ω₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
          n 0 (init.denote e₁, cs.get e₁) w₁).2
        (loopDenote (fun i st w => c.denote ω₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
          (fun i st w => body.denote ω₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
          n 0 (init.denote e₂, cs.get e₂) w₂).2) := by
  have hR : ∀ st₁ st₂, RL.Agree D o (.pair ra rc) st₁ st₂ →
      ∀ i : UInt64, EnvAgree D o (.cons (t := Ty.u64) (.whole Lat.bot) (.cons ra Λi))
        (.cons i (.cons st₁.1 (cs.set e₁ st₁.2))) (.cons i (.cons st₂.1 (cs.set e₂ st₂.2))) :=
    fun st₁ st₂ h i => .cons (RL.Agree.refl _ _) (.cons h.1 (hcw.agree he h.2))
  by_cases hl : lo o ℓ
  · exact loop_sound (RL.Agree D o (.pair ra rc)) hl _ _ _ _ _ _ _ _
      (fun i _ _ _ _ hR' hw' => ihc (hR _ _ hR' i) hw')
      (fun i _ _ _ _ hR' hw' => ihb (hR _ _ hR' i) hw')
      n 0 _ _ w₁ w₂ ⟨hinit.agree he, hle.agree (hcr.agree he)⟩ hw
  · have hpc' := fun pc' => not_lo_join_r (o := o) (pc := pc') hl
    exact outcome_high
      (loop_confined _ _ _ _ (fun i a w => hc.confined (hpc' _) ω₁ _ w)
        (fun i a w => hb.confined (hpc' _) ω₁ _ w) n 0 _ w₁)
      (loop_confined _ _ _ _ (fun i a w => hc.confined (hpc' _) ω₂ _ w)
        (fun i a w => hb.confined (hpc' _) ω₂ _ w) n 0 _ w₂) hw
      ⟨hra.high hl _ _, hrc.high hl _ _⟩

/-- Two runs of an extern call that writes into the program's buffers continue in environments
and worlds that agree for the observer. -/
theorem extMut_agree (hD : Lawful D) {ω₁ ω₂ : Oracle} (hω : OAgree o pol ω₁ ω₂)
    {Γ : List Ty} {Λ Λ' : LEnv L T Γ} {sig : ExtSig} {args : EArgs Γ sig.params} {ℓ : L}
    (hin : EIn D Λ args ℓ) (hl : Lat.le ℓ (pol.ext sig.sym).sink = true)
    (hf : EFill D Λ args (Lat.join (pol.ext sig.sym).sink (pol.ext sig.sym).out) Λ Λ')
    {e₁ e₂ : Env Γ} {w₁ w₂ : World} (he : EnvAgree D o Λ e₁ e₂) (hw : WAgree o pol w₁ w₂) :
    EnvAgree D o (.cons (t := Ty.u64) (.whole (Lat.join (pol.ext sig.sym).sink (pol.ext sig.sym).result)) Λ')
      (.cons (t := Ty.u64) (w₁.ask ω₁ (sig.call args e₁) sig.noreturn).1.result
        (args.fill e₁ e₁ (fitOut (sig.call args e₁).outCaps
          (w₁.ask ω₁ (sig.call args e₁) sig.noreturn).1.bytesOut)))
      (.cons (t := Ty.u64) (w₂.ask ω₂ (sig.call args e₂) sig.noreturn).1.result
        (args.fill e₂ e₂ (fitOut (sig.call args e₂).outCaps
          (w₂.ask ω₂ (sig.call args e₂) sig.noreturn).1.bytesOut))) ∧
    WAgree o pol (w₁.ask ω₁ (sig.call args e₁) sig.noreturn).2
      (w₂.ask ω₂ (sig.call args e₂) sig.noreturn).2 := by
  by_cases hsk : lo o (pol.ext sig.sym).sink
  · have hc : sig.call args e₁ = sig.call args e₂ := hin.call_eq he (lo_of_le hl hsk)
    rw [hc]
    obtain ⟨hw', hr, ho⟩ := ask_agree hω hw (sig.call args e₂) sig.noreturn hsk
    exact ⟨⟨fun hlab => hr (lo_join.mp hlab).2,
      hf.agree hD he he fun hlab => ho (lo_join.mp hlab).2⟩, hw'⟩
  · exact ⟨⟨fun hlab => absurd (lo_join.mp hlab).1 hsk,
      hf.agree hD he he fun hlab => absurd (lo_join.mp hlab).1 hsk⟩,
      ask_agree_high (c₁ := sig.call args e₁) (c₂ := sig.call args e₂) hw rfl _ hsk⟩

/-- **Noninterference.** Two runs of a term with a flow derivation, from environments and worlds
that agree for the observer at `o` and under oracles that agree for the observer, either receive
different values from an endorser at the same position of their endorse logs, or have equal endorse
logs, results that agree under the derived label and worlds that agree for the observer. -/
theorem Flows.sound (hD : Lawful D) {ω₁ ω₂ : Oracle} (hω : OAgree o pol ω₁ ω₂)
    {Γ : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {e : Exp Γ t} {r : RL L T t}
    (h : Flows pol cap D pc Λ e r) :
    ∀ {e₁ e₂ : Env Γ} {w₁ w₂ : World}, EnvAgree D o Λ e₁ e₂ → WAgree o pol w₁ w₂ →
      Outcome (e.elog pol.endorsers ω₁ e₁ w₁) (e.elog pol.endorsers ω₂ e₂ w₂)
        (RL.Agree D o r (e.denote ω₁ e₁ w₁).1 (e.denote ω₂ e₂ w₂).1 ∧
          WAgree o pol (e.denote ω₁ e₁ w₁).2 (e.denote ω₂ e₂ w₂).2) := by
  induction h with
  | atom ha => intro e₁ e₂ w₁ w₂ he hw; exact .of _ ⟨ha.agree he, hw⟩
  | let_ _ _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    exact (ih₁ he hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr, he⟩ hw'
  | @ite _ _ _ _ c _ _ ℓ _ hc _ h₁ h₂ hle ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    by_cases hl : lo o ℓ
    · have hce := hc.eq he hl
      simp only [Exp.denote, Exp.elog, hce]
      cases c.denote e₂
      · exact ih₂ he hw
      · exact ih₁ he hw
    · have hpc' := fun pc' => not_lo_join_r (o := o) (pc := pc') hl
      have hh := hle.high (D := D) hl
      cases hc1 : c.denote e₁ <;> cases hc2 : c.denote e₂ <;>
        simp only [Exp.denote, Exp.elog, hc1, hc2]
      · exact outcome_high (h₂.confined (hpc' _) ω₁ e₁ w₁) (h₂.confined (hpc' _) ω₂ e₂ w₂) hw (hh _ _)
      · exact outcome_high (h₂.confined (hpc' _) ω₁ e₁ w₁) (h₁.confined (hpc' _) ω₂ e₂ w₂) hw (hh _ _)
      · exact outcome_high (h₁.confined (hpc' _) ω₁ e₁ w₁) (h₂.confined (hpc' _) ω₂ e₂ w₂) hw (hh _ _)
      · exact outcome_high (h₁.confined (hpc' _) ω₁ e₁ w₁) (h₁.confined (hpc' _) ω₂ e₂ w₂) hw (hh _ _)
  | prim ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨fun hl => by simp only [Exp.denote, ha.eq he hl], hw⟩
  | call hn ha _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog, lookup_none hn, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    exact ih (ha.agree he) hw
  | callE hs _ ha _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog, lookup_some hs, ↓reduceIte]
    exact (ih (ha.agree he) hw).bind fun ⟨_, hw'⟩ => (Outcome.entry _ _).mono fun heq =>
      ⟨fun _ => eq_of_heq (Sigma.mk.inj heq).2, hw'⟩
  | ok ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨fun hl => by simp only [Exp.denote, ha.eq he hl], hw⟩
  | err ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨fun hl => by simp only [Exp.denote, ha.eq he hl], hw⟩
  | @match_ _ _ _ _ _ _ s _ _ ℓ _ hs _ h₁ h₂ hle ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    by_cases hl : lo o ℓ
    · have hse := hs.eq he hl
      simp only [Exp.denote, Exp.elog, hse]
      cases s.denote e₂ <;> simp only [Except.elim_error, Except.elim_ok]
      · exact ih₁ ⟨fun _ => rfl, he⟩ hw
      · exact ih₂ ⟨fun _ => rfl, he⟩ hw
    · have hpc' := fun pc' => not_lo_join_r (o := o) (pc := pc') hl
      have hh := hle.high (D := D) hl
      cases hc1 : (s.denote e₁ : Except _ _) <;> cases hc2 : (s.denote e₂ : Except _ _) <;>
        simp only [Exp.denote, Exp.elog, hc1, hc2, Except.elim_error, Except.elim_ok]
      · exact outcome_high (h₁.confined (hpc' _) ω₁ _ w₁) (h₁.confined (hpc' _) ω₂ _ w₂) hw (hh _ _)
      · exact outcome_high (h₁.confined (hpc' _) ω₁ _ w₁) (h₂.confined (hpc' _) ω₂ _ w₂) hw (hh _ _)
      · exact outcome_high (h₂.confined (hpc' _) ω₁ _ w₁) (h₁.confined (hpc' _) ω₂ _ w₂) hw (hh _ _)
      · exact outcome_high (h₂.confined (hpc' _) ω₁ _ w₁) (h₂.confined (hpc' _) ω₂ _ w₂) hw (hh _ _)
  | @ext _ _ _ sig args _ hin hl _ _ =>
    intro e₁ e₂ w₁ w₂ he hw
    refine .of _ ?_
    simp only [Exp.denote]
    rw [← World.ask_snd, ← World.ask_snd, World.call_fst_eq, World.call_fst_eq, hw.1]
    by_cases hsk : lo o (pol.ext sig.sym).sink
    · have hc : sig.call args e₁ = sig.call args e₂ := hin.call_eq he (lo_of_le hl hsk)
      rw [hc]
      obtain ⟨hw', hr, ho⟩ := ask_agree hω hw (sig.call args e₂) sig.noreturn hsk
      refine ⟨fun hlab => ?_, hw'⟩
      obtain ⟨_, hlab⟩ := lo_join.mp hlab
      obtain ⟨hres, hout⟩ := lo_join.mp hlab
      split
      · rfl
      · exact Call.value_congr _ (hr hres) (ho hout)
    · exact ⟨fun hlab => absurd (lo_join.mp hlab).1 hsk,
        ask_agree_high (c₁ := sig.call args e₁) (c₂ := sig.call args e₂) hw rfl _ hsk⟩
  | @extMut _ _ _ _ _ sig args _ _ _ hin hl _ _ hf _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog]
    obtain ⟨h1, h2⟩ := extMut_agree hD hω (sig := sig) (args := args) hin hl hf he hw
    exact ih h1 h2
  | mk ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨fun hl => by simp only [Exp.denote, ha.eq he hl], hw⟩
  | mkTup ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨LEnv.toRL_agree (ha.agree he), hw⟩
  | @mkPair _ _ _ _ _ args _ _ ha =>
    intro e₁ e₂ w₁ w₂ he hw
    have hh := ha.agree he
    refine .of _ ⟨?_, hw⟩
    simp only [Exp.denote]
    generalize args.denote e₁ = v₁ at hh ⊢
    generalize args.denote e₂ = v₂ at hh ⊢
    cases v₁ with | cons x v₁ => cases v₁ with | cons y v₁ =>
    cases v₂ with | cons x' v₂ => cases v₂ with | cons y' v₂ =>
    exact ⟨hh.1, hh.2.1⟩
  | read hp =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨hp.agree he, hw⟩
  | assign ha hp _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    exact ih (hp.agree hD he (ha.agree he)) hw
  | @case _ _ _ _ _ _ _ s sp _ _ ℓ _ hs _ h₁ h₂ hle ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    by_cases hl : lo o ℓ
    · have hse := hs.eq he hl
      simp only [Exp.denote, Exp.elog, hse]
      cases sp.split (s.denote e₂) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · exact ih₁ ⟨fun _ => rfl, he⟩ hw
      · exact ih₂ ⟨fun _ => rfl, he⟩ hw
    · have hpc' := fun pc' => not_lo_join_r (o := o) (pc := pc') hl
      have hh := hle.high (D := D) hl
      cases hc1 : sp.split (s.denote e₁) <;> cases hc2 : sp.split (s.denote e₂) <;>
        simp only [Exp.denote, Exp.elog, hc1, hc2, Sum.elim_inl, Sum.elim_inr]
      · exact outcome_high (h₁.confined (hpc' _) ω₁ _ w₁) (h₁.confined (hpc' _) ω₂ _ w₂) hw (hh _ _)
      · exact outcome_high (h₁.confined (hpc' _) ω₁ _ w₁) (h₂.confined (hpc' _) ω₂ _ w₂) hw (hh _ _)
      · exact outcome_high (h₂.confined (hpc' _) ω₁ _ w₁) (h₁.confined (hpc' _) ω₂ _ w₂) hw (hh _ _)
      · exact outcome_high (h₂.confined (hpc' _) ω₁ _ w₁) (h₂.confined (hpc' _) ω₂ _ w₂) hw (hh _ _)
  | put hp hi ha hw' _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    exact ih (hw'.agree hD he fun hl => by
      simp only [hp.agree he hl, hi.eq he hl, ha.eq he hl]) hw
  | take hp hi hw' _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    exact ih ⟨fun hl => by simp only [hp.agree he hl, hi.eq he hl],
      hw'.agree hD he fun hl => by simp only [hp.agree he hl, hi.eq he hl]⟩ hw
  | @borrowShr _ _ _ _ _ _ p _ _ _ _ _ hp _ _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    exact (ih₁ (e₁ := .cons (p.get e₁) e₁) (e₂ := .cons (p.get e₂) e₂) ⟨hp.agree he, he⟩
      hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr, he⟩ hw'
  | @borrowMut _ _ _ _ _ _ _ p _ _ _ _ _ _ hp _ hpw _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    exact (ih₁ (e₁ := .cons (p.get e₁) e₁) (e₂ := .cons (p.get e₂) e₂) ⟨hp.agree he, he⟩
      hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr.1, hpw.agree hD he hr.2⟩ hw'
  | callRef hn ha _ hwb _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog, lookup_none hn, Bool.false_eq_true, ↓reduceIte,
      List.nil_append]
    exact (ih₁ (ha.agree he) hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr.1, hwb.agree hD he hr.2⟩ hw'
  | callRefE hs _ ha _ hwb _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog, lookup_some hs, ↓reduceIte]
    refine (ih₁ (ha.agree he) hw).bind fun ⟨_, hw'⟩ => (Outcome.entry _ _).bind fun heq => ?_
    have hv := eq_of_heq (Sigma.mk.inj heq).2
    exact ih₂ ⟨fun _ => by rw [hv], hwb.agree hD he fun _ => by rw [hv]⟩ hw'
  | guard hp =>
    intro e₁ e₂ w₁ w₂ he hw
    refine .of _ ⟨fun hl => ?_, hw⟩
    have := hp.eq he hl
    simp only [Exp.denote, Guard.denote]
    exact ite_cond_congr (by rw [this])
  | @loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinit hcr hle hcw _ hc hb hra hrc _ ihc ihb ihk =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog]
    exact (loop_agree hω hinit hcr hle hcw hc hb hra hrc (fun h h' => ihc h h')
      (fun h h' => ihb h h') he hw).bind fun ⟨hR', hw'⟩ => ihk ⟨hR'.1, hcw.agree he hR'.2⟩ hw'
  | sub _ hle ih =>
    intro e₁ e₂ w₁ w₂ he hw
    exact (ih he hw).mono fun ⟨hr, hw'⟩ => ⟨hle.agree hr, hw'⟩

/-- Noninterference when the two runs receive the same values from their endorsers: the results
agree under the derived label and the worlds agree for the observer. -/
theorem Flows.ni (hD : Lawful D) {ω₁ ω₂ : Oracle} (hω : OAgree o pol ω₁ ω₂)
    {Γ : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {e : Exp Γ t} {r : RL L T t}
    (h : Flows pol cap D pc Λ e r) {e₁ e₂ : Env Γ} {w₁ w₂ : World} (he : EnvAgree D o Λ e₁ e₂)
    (hw : WAgree o pol w₁ w₂)
    (hlog : e.elog pol.endorsers ω₁ e₁ w₁ = e.elog pol.endorsers ω₂ e₂ w₂) :
    RL.Agree D o r (e.denote ω₁ e₁ w₁).1 (e.denote ω₂ e₂ w₂).1 ∧
      WAgree o pol (e.denote ω₁ e₁ w₁).2 (e.denote ω₂ e₂ w₂).2 := by
  rcases h.sound hD hω he hw with hd | ⟨_, hp⟩
  · exact absurd hlog hd.ne
  · exact hp

/-! ## Programs -/

/-- The endorse log of a program after `init` and `n` steps. -/
def _root_.Millipede.Program.elog (E : List String) (p : Program) (ω : Oracle) : Nat → List Entry
  | 0 => p.init.elog E ω .nil World.init
  | n + 1 => Program.elog E p ω n ++ p.step.elog E ω (.cons (p.run ω n).1 .nil) (p.run ω n).2

/-- **Noninterference of a program.** Given flow derivations for `init`, with no variables, and
for `step`, with the root labelled `rt`, whose results have labels at most `rt`, two runs under
oracles that agree for the observer at `o` either receive different values from an endorser at the
same position of their endorse logs, or have equal endorse logs, roots that agree under `rt` and
worlds that agree for the observer, after `init` and every number of steps. -/
theorem _root_.Millipede.Program.flow_sound (p : Program) {D : Decomp p.State} (hD : Lawful D)
    {rt ri rs : RL L p.State p.State} {pc pc' : L}
    (hi : Flows pol cap D pc .nil p.init ri) (hri : RL.Le ri rt)
    (hs : Flows pol cap D pc' (.cons rt .nil) p.step rs) (hrs : RL.Le rs rt)
    {ω₁ ω₂ : Oracle} (hω : OAgree o pol ω₁ ω₂) (n : Nat) :
    Outcome (p.elog pol.endorsers ω₁ n) (p.elog pol.endorsers ω₂ n)
      (RL.Agree D o rt (p.run ω₁ n).1 (p.run ω₂ n).1 ∧
        WAgree o pol (p.run ω₁ n).2 (p.run ω₂ n).2) := by
  induction n with
  | zero =>
    exact ((hi.sub hri).sound hD hω (e₁ := .nil) (e₂ := .nil) trivial (WAgree.refl _))
  | succ n ih =>
    exact ih.bind fun ⟨hr, hw⟩ =>
      (hs.sub hrs).sound hD hω (e₁ := .cons (p.run ω₁ n).1 .nil)
        (e₂ := .cons (p.run ω₂ n).1 .nil) ⟨hr, trivial⟩ hw

/-- Noninterference of a program whose two runs receive the same values from their endorsers: the
roots agree under `rt` and the traces show the observer the same events. -/
theorem _root_.Millipede.Program.flow_ni (p : Program) {D : Decomp p.State} (hD : Lawful D)
    {rt ri rs : RL L p.State p.State} {pc pc' : L}
    (hi : Flows pol cap D pc .nil p.init ri) (hri : RL.Le ri rt)
    (hs : Flows pol cap D pc' (.cons rt .nil) p.step rs) (hrs : RL.Le rs rt)
    {ω₁ ω₂ : Oracle} (hω : OAgree o pol ω₁ ω₂) (n : Nat)
    (hlog : p.elog pol.endorsers ω₁ n = p.elog pol.endorsers ω₂ n) :
    RL.Agree D o rt (p.run ω₁ n).1 (p.run ω₂ n).1 ∧
      (p.events ω₁ n).filterMap (Event.view o pol) =
        (p.events ω₂ n).filterMap (Event.view o pol) := by
  rcases p.flow_sound hD hi hri hs hrs hω n with hd | ⟨_, hr, hw⟩
  · exact absurd hlog hd.ne
  · exact ⟨hr, hw.2⟩

end Millipede.Flow
