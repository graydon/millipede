module

public import Millipede.Flow.Label

@[expose] public section

/-!
# Noninterference of the flow judgment

An observer at label `o` sees, of a value, every part whose label is at most `o` (`RL.Agree`), and
of a world, whether the program has exited and each event whose sink is at most `o`, with its
result and the bytes it wrote where their labels are at most `o` (`WAgree`). Two oracles agree for
the observer when they give answers that agree on what the observer sees to calls the observer
sees after histories that agree for the observer (`OAgree`).

`Flows.sound` is the noninterference theorem. For a term with a derivation of `Flows pol cap pc Λ e
r`, two runs from environments and worlds that agree for the observer, under oracles that agree
for the observer, either receive different values from an endorser at the same position of their
endorse logs, or have equal endorse logs and produce results that agree under `r` and worlds that
agree for the observer. `Flows.confined` says that a term whose context label the observer does
not see adds nothing the observer sees and calls no endorser. `Program.flow_sound` extends the
theorem to every step of a program.

The theorem covers the result, the extern events and the exit of a run. Every Core term
terminates, so a run cannot leak by failing to terminate. It says nothing about the time a run
takes or the memory it touches.

## Theorem map

`Flows.sound` is proved by induction on the derivation. Its cases rest on the agreement lemmas of
the first sections (`ALab.agree`, `PRead.agree`, `PWrite.agree`, `EFill.agree` and their kin), on
`ask_agree` and `ask_agree_high` for an extern call, on `Flows.confined` for a branch the observer
does not see, and on `loop_agree` and `extMut_agree`. `Flows.ni` is its form for equal endorse
logs. `Program.flow_sound` and `Program.flow_ni` apply it to every step of a program, and the
checker of Millipede/Meta/Label.lean instantiates `Flows.sound` and `Program.flow_sound` for each
function and program it checks.
-/

namespace Millipede.Flow

variable {L : Type} [Lat L] (o : L)

/-- Two values agree for the observer at `o` under the label `r`. -/
def RL.Agree : {t : Ty} → RL L t → t.carrier → t.carrier → Prop
  | _, .whole ℓ, x, y => lo o ℓ → x = y
  | _, .pair r₁ r₂, x, y => RL.Agree r₁ x.1 y.1 ∧ RL.Agree r₂ x.2 y.2
  | _, .field l r rest, x, y => RL.Agree r (l.get x) (l.get y) ∧ RL.Agree rest x y
  | _, .any, _, _ => True

/-- Two environments agree for the observer at `o` under the labels `Λ`. -/
def EnvAgree : {varTypes : List Ty} → LEnv L varTypes → Env varTypes → Env varTypes → Prop
  | _, .nil, _, _ => True
  | _, .cons r Λ, .cons x e₁, .cons y e₂ => RL.Agree o r x y ∧ EnvAgree Λ e₁ e₂

variable {o}

theorem RL.Agree.refl {t : Ty} (r : RL L t) (x : t.carrier) : RL.Agree o r x x := by
  induction r with
  | whole => intro; rfl
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁ _, ih₂ _⟩
  | field _ _ _ ih₁ ih₂ => exact ⟨ih₁ _, ih₂ _⟩
  | any => trivial

theorem RL.Le.agree {t : Ty} {r r' : RL L t} (h : RL.Le r r') {x y : t.carrier}
    (hxy : RL.Agree o r x y) : RL.Agree o r' x y := by
  induction h with
  | whole hab => exact fun hb => hxy (lo_of_le hab hb)
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁ hxy.1, ih₂ hxy.2⟩
  | wholePair _ _ ih₁ ih₂ => exact ⟨ih₁ fun h => by rw [hxy h], ih₂ fun h => by rw [hxy h]⟩
  | pairWhole _ _ ih₁ ih₂ =>
    intro h
    exact Prod.ext (ih₁ hxy.1 h) (ih₂ hxy.2 h)
  | field _ _ ih₁ ih₂ => exact ⟨ih₁ hxy.1, ih₂ hxy.2⟩
  | wholeField _ _ ih₁ ih₂ => exact ⟨ih₁ fun h => by rw [hxy h], ih₂ hxy⟩
  | any => trivial

theorem RL.GetField.agree {t u : Ty} {l : Lens t u} {r : RL L t} {r' : RL L u}
    (h : RL.GetField l r r') {x y : t.carrier} (hxy : RL.Agree o r x y) :
    RL.Agree o r' (l.get x) (l.get y) := by
  induction h with
  | here => exact hxy.1
  | there _ ih => exact ih hxy.2

theorem RL.Indep.agree {t u : Ty} {l : Lens t u} {r : RL L t} (h : RL.Indep l r)
    {x y : t.carrier} (hxy : RL.Agree o r x y) (a b : u.carrier) :
    RL.Agree o r (l.set x a) (l.set y b) := by
  induction h with
  | any => trivial
  | field hs _ ih => exact ⟨by rw [hs, hs]; exact hxy.1, ih hxy.2⟩

theorem RL.SetField.agree {t u : Ty} {l : Lens t u} {r' : RL L u} {r r'' : RL L t}
    (h : RL.SetField l r' r r'') {x y : t.carrier} (hxy : RL.Agree o r x y) {a b : u.carrier}
    (hab : RL.Agree o r' a b) : RL.Agree o r'' (l.set x a) (l.set y b) := by
  induction h with
  | here hg hi => exact ⟨by rw [hg, hg]; exact hab, hi.agree hxy.2 a b⟩
  | there hs _ ih => exact ⟨by rw [hs, hs]; exact hxy.1, ih hxy.2⟩

/-- Values whose label lies above a label the observer does not see agree for the observer. -/
theorem RL.Le.high {t : Ty} {ℓ : L} {r : RL L t} (h : RL.Le (.whole ℓ) r) (hℓ : ¬ lo o ℓ)
    (x y : t.carrier) : RL.Agree o r x y :=
  h.agree (fun hl => absurd hl hℓ)

theorem EnvAgree.cons {varTypes : List Ty} {t : Ty} {r : RL L t} {Λ : LEnv L varTypes} {x y : t.carrier}
    {e₁ e₂ : Env varTypes} (h : RL.Agree o r x y) (h' : EnvAgree o Λ e₁ e₂) :
    EnvAgree o (.cons r Λ) (.cons x e₁) (.cons y e₂) := ⟨h, h'⟩

theorem EnvAgree.get {varTypes : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂)
    {t : Ty} (m : Mem t varTypes) : RL.Agree o (Λ.get m) (e₁.get m) (e₂.get m) := by
  induction m with
  | here => cases Λ; cases e₁; cases e₂; exact h.1
  | there m ih => cases Λ; cases e₁; cases e₂; exact ih h.2

theorem EnvAgree.set {varTypes : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂)
    {t : Ty} (m : Mem t varTypes) {r : RL L t} {v₁ v₂ : t.carrier} (hv : RL.Agree o r v₁ v₂) :
    EnvAgree o (Λ.set m r) (e₁.set m v₁) (e₂.set m v₂) := by
  induction m with
  | here => cases Λ; cases e₁; cases e₂; exact ⟨hv, h.2⟩
  | there m ih => cases Λ; cases e₁; cases e₂; exact ⟨h.1, ih h.2⟩

theorem ALab.agree {varTypes : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂)
    {t : Ty} {a : Atom varTypes t} {r : RL L t} (ha : ALab Λ a r) :
    RL.Agree o r (a.denote e₁) (a.denote e₂) := by
  induction ha with
  | var m => exact h.get m
  | lit v => exact RL.Agree.refl _ _
  | sub _ hle ih => exact hle.agree ih

theorem ALab.eq {varTypes : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂)
    {t : Ty} {a : Atom varTypes t} {ℓ : L} (ha : ALab Λ a (.whole ℓ)) (hl : lo o ℓ) :
    a.denote e₁ = a.denote e₂ :=
  ha.agree h hl

theorem ArgsEnv.agree {varTypes ps : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes}
    (h : EnvAgree o Λ e₁ e₂) {args : Args varTypes ps} {Λ' : LEnv L ps} (ha : ArgsEnv Λ args Λ') :
    EnvAgree o Λ' (args.denote e₁) (args.denote e₂) := by
  induction ha with
  | nil => trivial
  | cons ha _ ih => exact ⟨ha.agree h, ih⟩

theorem ArgsLe.eq {varTypes ps : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes}
    (h : EnvAgree o Λ e₁ e₂) {args : Args varTypes ps} {ℓ : L} (ha : ArgsLe Λ args ℓ) (hl : lo o ℓ) :
    args.denote e₁ = args.denote e₂ := by
  induction ha with
  | nil => rfl
  | cons ha _ ih => simp only [Args.denote, ha.eq h hl, ih hl]

theorem LEnv.toRL_agree {ps : List Ty} {Λ : LEnv L ps} {v₁ v₂ : Env ps}
    (h : EnvAgree o Λ v₁ v₂) :
    RL.Agree o Λ.toRL (Flat.tupBuild ps v₁) (Flat.tupBuild ps v₂) := by
  induction Λ with
  | nil => cases v₁; cases v₂; intro; rfl
  | cons r Λ ih => cases v₁; cases v₂; exact ⟨h.1, ih h.2⟩


theorem PRead.agree {varTypes : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂)
    {t : Ty} {p : Place varTypes t} {r : RL L t} (hp : PRead Λ p r) :
    RL.Agree o r (p.get e₁) (p.get e₂) := by
  induction hp with
  | var m => exact h.get m
  | part _ _ hg ih => exact hg.agree ih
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

theorem RL.Built.agree {ps : List Ty} {t : Ty} {build : Env ps → t.carrier} {Λ : LEnv L ps}
    {r : RL L t} (h : RL.Built build Λ r) {v₁ v₂ : Env ps} (hv : EnvAgree o Λ v₁ v₂) :
    RL.Agree o r (build v₁) (build v₂) := by
  induction h with
  | any => trivial
  | field hg hle _ ih => exact ⟨by rw [hg, hg]; exact hle.agree (hv.get _), ih⟩

theorem PCheck.eq {varTypes : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂)
    {t : Ty} {p : Place varTypes t} {ℓ : L} (hp : PCheck Λ p ℓ) (hl : lo o ℓ) :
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

theorem PWrite.agree {varTypes : List Ty} {Λ Λ' : LEnv L varTypes} {t : Ty} {p : Place varTypes t}
    {r : RL L t} (hp : PWrite Λ p r Λ') : ∀ {e₁ e₂ : Env varTypes}, EnvAgree o Λ e₁ e₂ →
    ∀ {v₁ v₂ : t.carrier}, RL.Agree o r v₁ v₂ →
      EnvAgree o Λ' (p.set e₁ v₁) (p.set e₂ v₂) := by
  induction hp <;> intro e₁ e₂ h v₁ v₂ hv
  case var m _ => exact h.set m hv
  case part hr hs _ ih => exact ih h (hs.agree (hr.agree h) hv)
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

theorem RArgsEnv.agree {varTypes ps os : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes}
    (h : EnvAgree o Λ e₁ e₂) {args : RArgs varTypes ps os} {Λ' : LEnv L ps}
    (ha : RArgsEnv Λ args Λ') : EnvAgree o Λ' (args.denote e₁) (args.denote e₂) := by
  induction ha with
  | nil => trivial
  | own ha _ ih => exact ⟨ha.agree h, ih⟩
  | shr hp _ ih => exact ⟨hp.agree h, ih⟩
  | «mut» hp _ ih => exact ⟨hp.agree h, ih⟩

theorem RArgsWB.agree {varTypes ps os : List Ty} {Λ Λ' : LEnv L varTypes}
    {args : RArgs varTypes ps os} {r : RL L (Ty.tup os)} (hw : RArgsWB Λ args r Λ')
    {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂) {v₁ v₂ : (Ty.tup os).carrier}
    (hv : RL.Agree o r v₁ v₂) :
    EnvAgree o Λ' (args.writeBack e₁ v₁) (args.writeBack e₂ v₂) := by
  induction hw generalizing e₁ e₂ with
  | nil => exact h
  | own _ ih => exact ih h hv
  | shr _ ih => exact ih h hv
  | «mut» hp _ ih => exact ih (hp.agree h hv.1) hv.2
  | sub hle _ ih => exact ih h (hle.agree hv)

theorem EIn.parts_eq {varTypes : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂)
    {ℓ : L} (hl : lo o ℓ) {ps : List ExtParam} {as : EArgs varTypes ps} (ha : EIn Λ as ℓ) :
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
  | wordOut _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hl
    simp only [EArgs.words, EArgs.bytesIn, EArgs.outCaps, h1, h2, h3, and_self]

theorem EIn.call_eq {varTypes : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes} (h : EnvAgree o Λ e₁ e₂)
    {sig : ExtSig} {args : EArgs varTypes sig.params} {ℓ : L} (ha : EIn Λ args ℓ) (hl : lo o ℓ) :
    sig.call args e₁ = sig.call args e₂ := by
  obtain ⟨h1, h2, h3⟩ := EIn.parts_eq h hl ha
  simp only [ExtSig.call, h1, h2, h3]

theorem EFill.agree {varTypes : List Ty} {Λ₀ Λ Λ' : LEnv L varTypes} {ps : List ExtParam}
    {args : EArgs varTypes ps} {ℓ : L} (hf : EFill Λ₀ args ℓ Λ Λ') {e₁ e₂ : Env varTypes}
    (h₀ : EnvAgree o Λ₀ e₁ e₂) {f₁ f₂ : Env varTypes} (h : EnvAgree o Λ f₁ f₂)
    {b₁ b₂ : List (List UInt8)} (hb : lo o ℓ → b₁ = b₂) {hi₁ hi₂ : UInt64}
    (hhi : lo o ℓ → hi₁ = hi₂) :
    EnvAgree o Λ' (args.fill e₁ f₁ b₁ hi₁) (args.fill e₂ f₂ b₂ hi₂) := by
  induction hf generalizing f₁ f₂ b₁ b₂ with
  | nil => exact h
  | word _ ih => exact ih h hb hhi
  | bufIn _ ih => exact ih h hb hhi
  | bufOut _ ih => exact ih h (fun hl => by rw [hb hl]) hhi
  | sliceOut hr hlo hle hw _ ih =>
    refine ih (hw.agree h fun hl => ?_) (fun hl => by rw [hb hl]) hhi
    simp only [(hr.agree h) hl, hlo.eq h₀ hl, hb (lo_of_le hle hl)]
  | wordOut hw _ ih => exact ih (hw.agree h hhi) hb hhi

theorem CarryRead.agree {varTypes ts : List Ty} {Λ : LEnv L varTypes} {e₁ e₂ : Env varTypes}
    (h : EnvAgree o Λ e₁ e₂) {cs : Carry varTypes ts} {r : RL L (Ty.tup ts)}
    (hc : CarryRead Λ cs r) : RL.Agree o r (cs.get e₁) (cs.get e₂) := by
  induction hc with
  | nil => intro; rfl
  | cons m _ ih => exact ⟨h.get m, ih⟩
  | sub _ hle ih => exact hle.agree ih

theorem CarryWB.agree {varTypes ts : List Ty} {Λ Λ' : LEnv L varTypes} {cs : Carry varTypes ts}
    {r : RL L (Ty.tup ts)} (hc : CarryWB Λ cs r Λ') {e₁ e₂ : Env varTypes}
    (h : EnvAgree o Λ e₁ e₂) {v₁ v₂ : (Ty.tup ts).carrier} (hv : RL.Agree o r v₁ v₂) :
    EnvAgree o Λ' (cs.set e₁ v₁) (cs.set e₂ v₂) := by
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
sees them. A C function's second result word is written into a place, so it counts as written
output and agrees when the observer sees the extern's output. -/
def OAgree (oracle₁ oracle₂ : Oracle) : Prop :=
  ∀ (h₁ h₂ : List Event) (c : Call),
    h₁.filterMap (Event.view o pol) = h₂.filterMap (Event.view o pol) →
    lo o (pol.ext c.sym).sink →
    (lo o (pol.ext c.sym).result → (oracle₁.answer h₁ c).result = (oracle₂.answer h₂ c).result) ∧
    (lo o (pol.ext c.sym).out →
      fitOut c.outCaps (oracle₁.answer h₁ c).bytesOut = fitOut c.outCaps (oracle₂.answer h₂ c).bytesOut) ∧
    (lo o (pol.ext c.sym).out → (oracle₁.answer h₁ c).result2 = (oracle₂.answer h₂ c).result2)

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

theorem World.ask_halted' (oracle : Oracle) (c : Call) (nr : Bool) {w : World} (h : w.halted = true) :
    w.ask oracle c nr = (⟨0, [], 0⟩, w) := by
  simp [World.ask, h]

theorem World.ask_live (oracle : Oracle) (c : Call) {w : World} (h : w.halted = false) :
    w.ask oracle c false = (oracle.answer w.events c, ⟨w.events ++ [c.event (oracle.answer w.events c)], false⟩) := by
  simp [World.ask, h]

theorem World.ask_nr (oracle : Oracle) (c : Call) {w : World} (h : w.halted = false) :
    w.ask oracle c true = (⟨0, [], 0⟩, ⟨w.events ++ [c.event ⟨0, [], 0⟩], true⟩) := by
  simp [World.ask, h]

theorem filterMap_snoc {α β : Type} (f : α → Option β) (l : List α) (a : α) :
    (l ++ [a]).filterMap f = l.filterMap f ++ (f a).toList := by
  rw [List.filterMap_append]; simp only [List.filterMap_cons, List.filterMap_nil]
  cases f a <;> rfl

/-- A call that the observer sees, made in two worlds that agree for the observer under oracles
that agree for the observer, leaves worlds that agree and gives answers that agree where the
observer sees them. -/
theorem ask_agree {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂) {w₁ w₂ : World}
    (hw : WAgree o pol w₁ w₂) (c : Call) (nr : Bool) (hs : lo o (pol.ext c.sym).sink) :
    WAgree o pol (w₁.ask oracle₁ c nr).2 (w₂.ask oracle₂ c nr).2 ∧
    (lo o (pol.ext c.sym).result → (w₁.ask oracle₁ c nr).1.result = (w₂.ask oracle₂ c nr).1.result) ∧
    (lo o (pol.ext c.sym).out → fitOut c.outCaps (w₁.ask oracle₁ c nr).1.bytesOut =
      fitOut c.outCaps (w₂.ask oracle₂ c nr).1.bytesOut) ∧
    (lo o (pol.ext c.sym).out → (w₁.ask oracle₁ c nr).1.result2 = (w₂.ask oracle₂ c nr).1.result2) := by
  obtain ⟨hh, hv⟩ := hw
  cases h2 : w₂.halted
  · have h1 : w₁.halted = false := hh.trans h2
    cases nr
    · rw [World.ask_live _ _ h1, World.ask_live _ _ h2]
      obtain ⟨hr, ho, hr2⟩ := horacle w₁.events w₂.events c hv hs
      refine ⟨⟨rfl, ?_⟩, hr, ho, hr2⟩
      have hev : Event.view o pol (c.event (oracle₁.answer w₁.events c)) =
          Event.view o pol (c.event (oracle₂.answer w₂.events c)) := by
        simp only [lo] at hs hr ho
        simp only [Event.view, Call.event, hs, ↓reduceIte]
        by_cases h3 : Lat.le (pol.ext c.sym).result o = true <;>
          by_cases h4 : Lat.le (pol.ext c.sym).out o = true <;> simp_all
      simp only [filterMap_snoc, hv, hev]
    · rw [World.ask_nr _ _ h1, World.ask_nr _ _ h2]
      exact ⟨⟨rfl, by simp only [filterMap_snoc, hv]⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · rw [World.ask_halted' _ _ _ (hh.trans h2), World.ask_halted' _ _ _ h2]
    exact ⟨⟨hh, hv⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Calls with one symbol whose sink the observer does not see, made in two worlds that agree for
the observer, leave worlds that agree for the observer. -/
theorem ask_agree_high {oracle₁ oracle₂ : Oracle} {w₁ w₂ : World} (hw : WAgree o pol w₁ w₂) {c₁ c₂ : Call}
    (hsym : c₁.sym = c₂.sym) (nr : Bool) (hs : ¬ lo o (pol.ext c₁.sym).sink) :
    WAgree o pol (w₁.ask oracle₁ c₁ nr).2 (w₂.ask oracle₂ c₂ nr).2 := by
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
theorem ask_confined (oracle : Oracle) (w : World) (c : Call) (hs : ¬ lo o (pol.ext c.sym).sink) :
    WAgree o pol w (w.ask oracle c false).2 := by
  have n : ∀ r, Event.view o pol (c.event r) = none := fun r => Event.view_none hs
  cases h : w.halted
  · rw [World.ask_live _ _ h]
    exact ⟨h, by simp only [filterMap_snoc, n, Option.toList_none, List.append_nil]⟩
  · rw [World.ask_halted' _ _ _ h]; exact WAgree.refl _

theorem World.call_fst_eq (oracle : Oracle) (c : Call) (nr : Bool) (w : World) :
    (w.call oracle c nr).1 = if w.halted || nr then 0 else c.value (w.ask oracle c nr).1 := by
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
theorem find_none {pol : Policy L} {name : String} (h : pol.find name = none) :
    pol.endorsers.any (namesFn · name) = false := by
  simp only [Policy.find, List.find?_eq_none] at h
  simpa [Policy.endorsers, List.any_map] using h

omit [Lat L] in
theorem find_some {pol : Policy L} {name : String} {en : Endorsement L}
    (h : pol.find name = some en) : pol.endorsers.any (namesFn · name) = true := by
  unfold Policy.find at h
  simp only [Policy.endorsers, List.any_map, List.any_eq_true, Function.comp_apply]
  exact ⟨en, List.mem_of_find?_eq_some h, by have := List.find?_some h; exact this⟩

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
theorem Flows.confined {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {e : Exp [] varTypes t}
    {r : RL L t} (h : Flows pol cap pc Λ e r) (hpc : ¬ lo o pc) :
    ∀ (oracle : Oracle) (env : Env varTypes) (w : World),
      WAgree o pol w (e.denote oracle .nil env w).2 ∧ e.elog pol.endorsers oracle env w = [] := by
  induction h with
  | atom | prim | ok | err | mk | mkFields | mkTup | mkPair | read | guard =>
    intro oracle env w; exact ⟨WAgree.refl _, rfl⟩
  | let_ _ _ ih₁ ih₂ =>
    intro oracle env w
    obtain ⟨h1, h2⟩ := ih₁ hpc oracle env w
    obtain ⟨h3, h4⟩ := ih₂ hpc oracle (.cons (Exp.denote oracle .nil _ env w).1 env) (Exp.denote oracle .nil _ env w).2
    exact ⟨h1.trans h3, by simp [Exp.elog, h2, h4]⟩
  | @ite _ _ _ _ c _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro oracle env w
    cases hc : c.denote env <;> simp only [Exp.denote, Exp.elog, hc]
    · exact ih₂ (not_lo_join hpc) oracle env w
    · exact ih₁ (not_lo_join hpc) oracle env w
  | callB hn _ _ ih =>
    intro oracle env w
    obtain ⟨h1, h2⟩ := ih hpc oracle _ w
    exact ⟨h1, by simp only [Exp.elog, h2, find_none hn, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]⟩
  | callE _ hb => exact absurd (not_lo_of_bot hpc hb) id
  | match_ _ _ _ _ _ ih₁ ih₂ =>
    intro oracle env w
    simp only [Exp.denote, Exp.elog]
    split <;> rename_i h <;> simp only [h, Except.elim_error, Except.elim_ok]
    · exact ih₁ (not_lo_join hpc) oracle _ w
    · exact ih₂ (not_lo_join hpc) oracle _ w
  | case _ _ _ _ _ ih₁ ih₂ =>
    intro oracle env w
    simp only [Exp.denote, Exp.elog]
    split <;> rename_i h <;> simp only [h, Sum.elim_inl, Sum.elim_inr]
    · exact ih₁ (not_lo_join hpc) oracle _ w
    · exact ih₂ (not_lo_join hpc) oracle _ w
  | @ext _ _ _ sig _ _ _ _ hs hnr =>
    intro oracle env w
    have hsink : ¬ lo o (pol.ext sig.sym).sink := fun h => hpc (lo_of_le hs h)
    have hn : sig.noreturn = false := by
      cases h : sig.noreturn
      · rfl
      · exact absurd (not_lo_of_bot hpc (hnr h)) id
    refine ⟨?_, rfl⟩
    simp only [Exp.denote]
    rw [← World.ask_snd, hn]
    exact ask_confined oracle w _ hsink
  | @extMut _ _ _ _ _ sig _ _ _ _ _ _ hs hnr _ _ ih =>
    intro oracle env w
    have hsink : ¬ lo o (pol.ext sig.sym).sink := fun h => hpc (lo_of_le hs h)
    have hn : sig.noreturn = false := by
      cases h : sig.noreturn
      · rfl
      · exact absurd (not_lo_of_bot hpc (hnr h)) id
    simp only [Exp.denote, Exp.elog]
    obtain ⟨h1, h2⟩ := ih hpc oracle _ (w.ask oracle (sig.call _ env) sig.noreturn).2
    rw [hn] at h1 h2 ⊢
    exact ⟨(ask_confined oracle w _ hsink).trans h1, h2⟩
  | assign _ _ _ ih => intro oracle env w; exact ih hpc oracle _ w
  | put _ _ _ _ _ ih => intro oracle env w; exact ih hpc oracle _ w
  | take _ _ _ _ ih => intro oracle env w; exact ih hpc oracle _ w
  | borrowShr _ _ _ ih₁ ih₂ =>
    intro oracle env w
    obtain ⟨h1, h2⟩ := ih₁ hpc oracle _ w
    obtain ⟨h3, h4⟩ := ih₂ hpc oracle _ (Exp.denote oracle .nil _ _ w).2
    exact ⟨h1.trans h3, by simp [Exp.elog, h2, h4]⟩
  | borrowMut _ _ _ _ ih₁ ih₂ =>
    intro oracle env w
    obtain ⟨h1, h2⟩ := ih₁ hpc oracle _ w
    obtain ⟨h3, h4⟩ := ih₂ hpc oracle _ (Exp.denote oracle .nil _ _ w).2
    exact ⟨h1.trans h3, by simp [Exp.elog, h2, h4]⟩
  | borrowMut2 _ _ _ _ _ ih₁ ih₂ =>
    intro oracle env w
    obtain ⟨h1, h2⟩ := ih₁ hpc oracle _ w
    obtain ⟨h3, h4⟩ := ih₂ hpc oracle _ (Exp.denote oracle .nil _ _ w).2
    exact ⟨h1.trans h3, by simp [Exp.elog, h2, h4]⟩
  | callRefB hn _ _ _ _ ih₁ ih₂ =>
    intro oracle env w
    obtain ⟨h1, h2⟩ := ih₁ hpc oracle _ w
    obtain ⟨h3, h4⟩ := ih₂ hpc oracle _ (Exp.denote oracle .nil _ _ w).2
    exact ⟨h1.trans h3, by simp only [Exp.elog, h2, h4, find_none hn, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]⟩
  | callRefE _ hb => exact absurd (not_lo_of_bot hpc hb) id
  | loop _ _ _ _ _ _ _ _ _ _ ihc ihb ihk =>
    intro oracle env w
    obtain ⟨h1, h2⟩ := loop_confined _ _ _ _
      (fun i a w => ihc (not_lo_join hpc) oracle _ w) (fun i a w => ihb (not_lo_join hpc) oracle _ w)
      _ 0 _ w
    obtain ⟨h3, h4⟩ := ihk hpc oracle _ (loopDenote _ _ _ 0 _ w).2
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
theorem loop_agree {oracle₁ oracle₂ : Oracle} (_hω : OAgree o pol oracle₁ oracle₂) {varTypes ts : List Ty} {s : Ty} {pc : L}
    {Λ Λi : LEnv L varTypes} {n : Nat} {cs : Carry varTypes ts} {init : Atom varTypes s}
    {c : Exp [] (.usize :: s :: varTypes) .bool} {body : Exp [] (.usize :: s :: varTypes) (.pair s (.tup ts))}
    {ra : RL L s} {rc0 rc : RL L (Ty.tup ts)} {ℓ : L}
    (hinit : ALab Λ init ra) (hcr : CarryRead Λ cs rc0) (hle : RL.Le rc0 rc)
    (hcw : CarryWB Λ cs rc Λi)
    (hc : Flows pol cap (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) c (.whole ℓ))
    (hb : Flows pol cap (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) body (.pair ra rc))
    (hra : RL.Le (.whole ℓ) ra) (hrc : RL.Le (.whole ℓ) rc)
    (ihc : ∀ {e₁ e₂ : Env (.usize :: s :: varTypes)} {w₁ w₂ : World},
      EnvAgree o (.cons (.whole Lat.bot) (.cons ra Λi)) e₁ e₂ → WAgree o pol w₁ w₂ →
      Outcome (c.elog pol.endorsers oracle₁ e₁ w₁) (c.elog pol.endorsers oracle₂ e₂ w₂)
        (RL.Agree o (.whole ℓ) (c.denote oracle₁ .nil e₁ w₁).1 (c.denote oracle₂ .nil e₂ w₂).1 ∧
          WAgree o pol (c.denote oracle₁ .nil e₁ w₁).2 (c.denote oracle₂ .nil e₂ w₂).2))
    (ihb : ∀ {e₁ e₂ : Env (.usize :: s :: varTypes)} {w₁ w₂ : World},
      EnvAgree o (.cons (.whole Lat.bot) (.cons ra Λi)) e₁ e₂ → WAgree o pol w₁ w₂ →
      Outcome (body.elog pol.endorsers oracle₁ e₁ w₁) (body.elog pol.endorsers oracle₂ e₂ w₂)
        (RL.Agree o (.pair ra rc) (body.denote oracle₁ .nil e₁ w₁).1 (body.denote oracle₂ .nil e₂ w₂).1 ∧
          WAgree o pol (body.denote oracle₁ .nil e₁ w₁).2 (body.denote oracle₂ .nil e₂ w₂).2))
    {e₁ e₂ : Env varTypes} {w₁ w₂ : World} (he : EnvAgree o Λ e₁ e₂) (hw : WAgree o pol w₁ w₂) :
    Outcome
      (loopLog (fun i st w => c.denote oracle₁ .nil (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
        (fun i st w => body.denote oracle₁ .nil (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
        (fun i st w => c.elog pol.endorsers oracle₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
        (fun i st w => body.elog pol.endorsers oracle₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
        n 0 (init.denote e₁, cs.get e₁) w₁)
      (loopLog (fun i st w => c.denote oracle₂ .nil (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
        (fun i st w => body.denote oracle₂ .nil (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
        (fun i st w => c.elog pol.endorsers oracle₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
        (fun i st w => body.elog pol.endorsers oracle₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
        n 0 (init.denote e₂, cs.get e₂) w₂)
      (RL.Agree o (.pair ra rc)
        (loopDenote (fun i st w => c.denote oracle₁ .nil (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
          (fun i st w => body.denote oracle₁ .nil (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
          n 0 (init.denote e₁, cs.get e₁) w₁).1
        (loopDenote (fun i st w => c.denote oracle₂ .nil (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
          (fun i st w => body.denote oracle₂ .nil (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
          n 0 (init.denote e₂, cs.get e₂) w₂).1 ∧
      WAgree o pol
        (loopDenote (fun i st w => c.denote oracle₁ .nil (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
          (fun i st w => body.denote oracle₁ .nil (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
          n 0 (init.denote e₁, cs.get e₁) w₁).2
        (loopDenote (fun i st w => c.denote oracle₂ .nil (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
          (fun i st w => body.denote oracle₂ .nil (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
          n 0 (init.denote e₂, cs.get e₂) w₂).2) := by
  have hR : ∀ st₁ st₂, RL.Agree o (.pair ra rc) st₁ st₂ →
      ∀ i : UInt64, EnvAgree o (.cons (t := Ty.usize) (.whole Lat.bot) (.cons ra Λi))
        (.cons i (.cons st₁.1 (cs.set e₁ st₁.2))) (.cons i (.cons st₂.1 (cs.set e₂ st₂.2))) :=
    fun st₁ st₂ h i => .cons (RL.Agree.refl _ _) (.cons h.1 (hcw.agree he h.2))
  by_cases hl : lo o ℓ
  · exact loop_sound (RL.Agree o (.pair ra rc)) hl _ _ _ _ _ _ _ _
      (fun i _ _ _ _ hR' hw' => ihc (hR _ _ hR' i) hw')
      (fun i _ _ _ _ hR' hw' => ihb (hR _ _ hR' i) hw')
      n 0 _ _ w₁ w₂ ⟨hinit.agree he, hle.agree (hcr.agree he)⟩ hw
  · have hpc' := fun pc' => not_lo_join_r (o := o) (pc := pc') hl
    exact outcome_high
      (loop_confined _ _ _ _ (fun i a w => hc.confined (hpc' _) oracle₁ _ w)
        (fun i a w => hb.confined (hpc' _) oracle₁ _ w) n 0 _ w₁)
      (loop_confined _ _ _ _ (fun i a w => hc.confined (hpc' _) oracle₂ _ w)
        (fun i a w => hb.confined (hpc' _) oracle₂ _ w) n 0 _ w₂) hw
      ⟨hra.high hl _ _, hrc.high hl _ _⟩

/-- Two runs of an extern call that writes into the program's buffers continue in environments
and worlds that agree for the observer. -/
theorem extMut_agree {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂)
    {varTypes : List Ty} {Λ Λ' : LEnv L varTypes} {sig : ExtSig} {args : EArgs varTypes sig.params} {ℓ : L}
    (hin : EIn Λ args ℓ) (hl : Lat.le ℓ (pol.ext sig.sym).sink = true)
    (hf : EFill Λ args (Lat.join (pol.ext sig.sym).sink (pol.ext sig.sym).out) Λ Λ')
    {e₁ e₂ : Env varTypes} {w₁ w₂ : World} (he : EnvAgree o Λ e₁ e₂) (hw : WAgree o pol w₁ w₂) :
    EnvAgree o (.cons (t := Ty.u64) (.whole (Lat.join (pol.ext sig.sym).sink (pol.ext sig.sym).result)) Λ')
      (.cons (t := Ty.u64) (w₁.ask oracle₁ (sig.call args e₁) sig.noreturn).1.result
        (args.fill e₁ e₁ (fitOut (sig.call args e₁).outCaps
          (w₁.ask oracle₁ (sig.call args e₁) sig.noreturn).1.bytesOut)
          (w₁.ask oracle₁ (sig.call args e₁) sig.noreturn).1.result2))
      (.cons (t := Ty.u64) (w₂.ask oracle₂ (sig.call args e₂) sig.noreturn).1.result
        (args.fill e₂ e₂ (fitOut (sig.call args e₂).outCaps
          (w₂.ask oracle₂ (sig.call args e₂) sig.noreturn).1.bytesOut)
          (w₂.ask oracle₂ (sig.call args e₂) sig.noreturn).1.result2)) ∧
    WAgree o pol (w₁.ask oracle₁ (sig.call args e₁) sig.noreturn).2
      (w₂.ask oracle₂ (sig.call args e₂) sig.noreturn).2 := by
  by_cases hsk : lo o (pol.ext sig.sym).sink
  · have hc : sig.call args e₁ = sig.call args e₂ := hin.call_eq he (lo_of_le hl hsk)
    rw [hc]
    obtain ⟨hw', hr, ho, hr2⟩ := ask_agree horacle hw (sig.call args e₂) sig.noreturn hsk
    exact ⟨⟨fun hlab => hr (lo_join.mp hlab).2,
      hf.agree he he (fun hlab => ho (lo_join.mp hlab).2) (fun hlab => hr2 (lo_join.mp hlab).2)⟩, hw'⟩
  · exact ⟨⟨fun hlab => absurd (lo_join.mp hlab).1 hsk,
      hf.agree he he (fun hlab => absurd (lo_join.mp hlab).1 hsk)
        (fun hlab => absurd (lo_join.mp hlab).1 hsk)⟩,
      ask_agree_high (c₁ := sig.call args e₁) (c₂ := sig.call args e₂) hw rfl _ hsk⟩

/-- The soundness claim of `Flows.sound` for the term `e` in label environment `Λ` with result label
`r`: two runs from agreeing environments and worlds either receive different values from an endorser,
or have equal endorse logs, agreeing results and agreeing worlds. -/
def Flows.SoundOn (oracle₁ oracle₂ : Oracle) (o : L) (pol : Policy L) {varTypes : List Ty} {t : Ty}
    (Λ : LEnv L varTypes) (e : Exp [] varTypes t) (r : RL L t) : Prop :=
  ∀ {e₁ e₂ : Env varTypes} {w₁ w₂ : World}, EnvAgree o Λ e₁ e₂ → WAgree o pol w₁ w₂ →
    Outcome (e.elog pol.endorsers oracle₁ e₁ w₁) (e.elog pol.endorsers oracle₂ e₂ w₂)
      (RL.Agree o r (e.denote oracle₁ .nil e₁ w₁).1 (e.denote oracle₂ .nil e₂ w₂).1 ∧
        WAgree o pol (e.denote oracle₁ .nil e₁ w₁).2 (e.denote oracle₂ .nil e₂ w₂).2)

/-- The soundness claim of `Flows.sound` holds for a conditional, given that it holds for the subterms. -/
theorem Flows.sound_ite {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂)
    {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {c : Atom varTypes .bool}
    {eThen eElse : Exp [] varTypes t} {ℓ : L} {r : RL L t} (hc : ALab Λ c (.whole ℓ))
    (h₁ : Flows pol cap (Lat.join pc ℓ) Λ eThen r) (h₂ : Flows pol cap (Lat.join pc ℓ) Λ eElse r)
    (hle : RL.Le (.whole ℓ) r) (ih₁ : Flows.SoundOn oracle₁ oracle₂ o pol Λ eThen r) (ih₂ : Flows.SoundOn oracle₁ oracle₂ o pol Λ eElse r) :
    Flows.SoundOn oracle₁ oracle₂ o pol Λ (.ite c eThen eElse) r := by
  intro e₁ e₂ w₁ w₂ he hw
  by_cases hl : lo o ℓ
  · have hce := hc.eq he hl
    simp only [Exp.denote, Exp.elog, hce]
    cases c.denote e₂
    · exact ih₂ he hw
    · exact ih₁ he hw
  · have hpc' := fun pc' => not_lo_join_r (o := o) (pc := pc') hl
    have hh := hle.high hl
    cases hc1 : c.denote e₁ <;> cases hc2 : c.denote e₂ <;>
      simp only [Exp.denote, Exp.elog, hc1, hc2]
    · exact outcome_high (h₂.confined (hpc' _) oracle₁ e₁ w₁) (h₂.confined (hpc' _) oracle₂ e₂ w₂) hw (hh _ _)
    · exact outcome_high (h₂.confined (hpc' _) oracle₁ e₁ w₁) (h₁.confined (hpc' _) oracle₂ e₂ w₂) hw (hh _ _)
    · exact outcome_high (h₁.confined (hpc' _) oracle₁ e₁ w₁) (h₂.confined (hpc' _) oracle₂ e₂ w₂) hw (hh _ _)
    · exact outcome_high (h₁.confined (hpc' _) oracle₁ e₁ w₁) (h₁.confined (hpc' _) oracle₂ e₂ w₂) hw (hh _ _)

/-- The soundness claim of `Flows.sound` holds for a match on a result, given that it holds for the subterms. -/
theorem Flows.sound_match_ {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂)
    {varTypes : List Ty} {ε α t : Ty} {pc : L} {Λ : LEnv L varTypes}
    {s : Atom varTypes (.result ε α)} {eE : Exp [] (ε :: varTypes) t} {eO : Exp [] (α :: varTypes) t}
    {ℓ : L} {r : RL L t} (hs : ALab Λ s (.whole ℓ))
    (h₁ : Flows pol cap (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eE r)
    (h₂ : Flows pol cap (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eO r) (hle : RL.Le (.whole ℓ) r)
    (ih₁ : Flows.SoundOn oracle₁ oracle₂ o pol (.cons (.whole ℓ) Λ) eE r) (ih₂ : Flows.SoundOn oracle₁ oracle₂ o pol (.cons (.whole ℓ) Λ) eO r) :
    Flows.SoundOn oracle₁ oracle₂ o pol Λ (.match_ s eE eO) r := by
  intro e₁ e₂ w₁ w₂ he hw
  by_cases hl : lo o ℓ
  · have hse := hs.eq he hl
    simp only [Exp.denote, Exp.elog, hse]
    cases s.denote e₂ <;> simp only [Except.elim_error, Except.elim_ok]
    · exact ih₁ ⟨fun _ => rfl, he⟩ hw
    · exact ih₂ ⟨fun _ => rfl, he⟩ hw
  · have hpc' := fun pc' => not_lo_join_r (o := o) (pc := pc') hl
    have hh := hle.high hl
    cases hc1 : (s.denote e₁ : Except _ _) <;> cases hc2 : (s.denote e₂ : Except _ _) <;>
      simp only [Exp.denote, Exp.elog, hc1, hc2, Except.elim_error, Except.elim_ok]
    · exact outcome_high (h₁.confined (hpc' _) oracle₁ _ w₁) (h₁.confined (hpc' _) oracle₂ _ w₂) hw (hh _ _)
    · exact outcome_high (h₁.confined (hpc' _) oracle₁ _ w₁) (h₂.confined (hpc' _) oracle₂ _ w₂) hw (hh _ _)
    · exact outcome_high (h₂.confined (hpc' _) oracle₁ _ w₁) (h₁.confined (hpc' _) oracle₂ _ w₂) hw (hh _ _)
    · exact outcome_high (h₂.confined (hpc' _) oracle₁ _ w₁) (h₂.confined (hpc' _) oracle₂ _ w₂) hw (hh _ _)

/-- The soundness claim of `Flows.sound` holds for an extern call, given that it holds for the subterms. -/
theorem Flows.sound_ext {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂)
    {varTypes : List Ty} {Λ : LEnv L varTypes} {sig : ExtSig}
    {args : EArgs varTypes sig.params} {ℓ : L} (hin : EIn Λ args ℓ)
    (hl : Lat.le ℓ (pol.ext sig.sym).sink = true) :
    Flows.SoundOn oracle₁ oracle₂ o pol Λ (.ext sig args)
      (.whole (Lat.join (pol.ext sig.sym).sink (Lat.join (pol.ext sig.sym).result (pol.ext sig.sym).out))) := by
  intro e₁ e₂ w₁ w₂ he hw
  refine .of _ ?_
  simp only [Exp.denote]
  rw [← World.ask_snd, ← World.ask_snd, World.call_fst_eq, World.call_fst_eq, hw.1]
  by_cases hsk : lo o (pol.ext sig.sym).sink
  · have hc : sig.call args e₁ = sig.call args e₂ := hin.call_eq he (lo_of_le hl hsk)
    rw [hc]
    obtain ⟨hw', hr, ho, -⟩ := ask_agree horacle hw (sig.call args e₂) sig.noreturn hsk
    refine ⟨fun hlab => ?_, hw'⟩
    obtain ⟨_, hlab⟩ := lo_join.mp hlab
    obtain ⟨hres, hout⟩ := lo_join.mp hlab
    split
    · rfl
    · exact Call.value_congr _ (hr hres) (ho hout)
  · exact ⟨fun hlab => absurd (lo_join.mp hlab).1 hsk,
      ask_agree_high (c₁ := sig.call args e₁) (c₂ := sig.call args e₂) hw rfl _ hsk⟩

/-- The soundness claim of `Flows.sound` holds for a case split, given that it holds for the subterms. -/
theorem Flows.sound_case {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂)
    {varTypes : List Ty} {t p q u : Ty} {pc : L} {Λ : LEnv L varTypes}
    {s : Atom varTypes t} {sp : Split t p q} {eP : Exp [] (p :: varTypes) u}
    {eQ : Exp [] (q :: varTypes) u} {ℓ : L} {r : RL L u} (hs : ALab Λ s (.whole ℓ))
    (h₁ : Flows pol cap (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eP r)
    (h₂ : Flows pol cap (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eQ r) (hle : RL.Le (.whole ℓ) r)
    (ih₁ : Flows.SoundOn oracle₁ oracle₂ o pol (.cons (.whole ℓ) Λ) eP r) (ih₂ : Flows.SoundOn oracle₁ oracle₂ o pol (.cons (.whole ℓ) Λ) eQ r) :
    Flows.SoundOn oracle₁ oracle₂ o pol Λ (.case s sp eP eQ) r := by
  intro e₁ e₂ w₁ w₂ he hw
  by_cases hl : lo o ℓ
  · have hse := hs.eq he hl
    simp only [Exp.denote, Exp.elog, hse]
    cases sp.split (s.denote e₂) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact ih₁ ⟨fun _ => rfl, he⟩ hw
    · exact ih₂ ⟨fun _ => rfl, he⟩ hw
  · have hpc' := fun pc' => not_lo_join_r (o := o) (pc := pc') hl
    have hh := hle.high hl
    cases hc1 : sp.split (s.denote e₁) <;> cases hc2 : sp.split (s.denote e₂) <;>
      simp only [Exp.denote, Exp.elog, hc1, hc2, Sum.elim_inl, Sum.elim_inr]
    · exact outcome_high (h₁.confined (hpc' _) oracle₁ _ w₁) (h₁.confined (hpc' _) oracle₂ _ w₂) hw (hh _ _)
    · exact outcome_high (h₁.confined (hpc' _) oracle₁ _ w₁) (h₂.confined (hpc' _) oracle₂ _ w₂) hw (hh _ _)
    · exact outcome_high (h₂.confined (hpc' _) oracle₁ _ w₁) (h₁.confined (hpc' _) oracle₂ _ w₂) hw (hh _ _)
    · exact outcome_high (h₂.confined (hpc' _) oracle₁ _ w₁) (h₂.confined (hpc' _) oracle₂ _ w₂) hw (hh _ _)

/-- The soundness claim of `Flows.sound` holds for a pair construction, because the two components
of the arguments agree under their labels. -/
theorem Flows.sound_mkPair {oracle₁ oracle₂ : Oracle} {varTypes : List Ty} {a b : Ty} {Λ : LEnv L varTypes}
    {r₁ : RL L a} {r₂ : RL L b} (args : Args varTypes [a, b])
    (ha : ArgsEnv Λ args (.cons r₁ (.cons r₂ .nil))) :
    Flows.SoundOn oracle₁ oracle₂ o pol Λ (.mk (Ctor.pairMk a b) args) (.pair r₁ r₂) := by
  intro e₁ e₂ w₁ w₂ he hw
  have hh := ha.agree he
  refine .of _ ⟨?_, hw⟩
  simp only [Exp.denote]
  generalize args.denote e₁ = v₁ at hh ⊢
  generalize args.denote e₂ = v₂ at hh ⊢
  cases v₁ with | cons x v₁ => cases v₁ with | cons y v₁ =>
  cases v₂ with | cons x' v₂ => cases v₂ with | cons y' v₂ =>
  exact ⟨hh.1, hh.2.1⟩

/-- Two runs of a term with a flow derivation, from environments and worlds
that agree for the observer at `o` and under oracles that agree for the observer, either receive
different values from an endorser at the same position of their endorse logs, or have equal endorse
logs, results that agree under the derived label and worlds that agree for the observer. -/
theorem Flows.sound {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂)
    {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {e : Exp [] varTypes t} {r : RL L t}
    (h : Flows pol cap pc Λ e r) :
    ∀ {e₁ e₂ : Env varTypes} {w₁ w₂ : World}, EnvAgree o Λ e₁ e₂ → WAgree o pol w₁ w₂ →
      Outcome (e.elog pol.endorsers oracle₁ e₁ w₁) (e.elog pol.endorsers oracle₂ e₂ w₂)
        (RL.Agree o r (e.denote oracle₁ .nil e₁ w₁).1 (e.denote oracle₂ .nil e₂ w₂).1 ∧
          WAgree o pol (e.denote oracle₁ .nil e₁ w₁).2 (e.denote oracle₂ .nil e₂ w₂).2) := by
  induction h with
  | atom ha => intro e₁ e₂ w₁ w₂ he hw; exact .of _ ⟨ha.agree he, hw⟩
  | let_ _ _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    exact (ih₁ he hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr, he⟩ hw'
  | @ite _ _ _ _ c _ _ ℓ _ hc _ h₁ h₂ hle ih₁ ih₂ => exact Flows.sound_ite horacle hc h₁ h₂ hle ih₁ ih₂
  | prim ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨fun hl => by simp only [Exp.denote, ha.eq he hl], hw⟩
  | callB hn ha _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog, find_none hn, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    exact ih (ha.agree he) hw
  | callE hs _ ha _ _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog, find_some hs, ↓reduceIte]
    exact (ih (ha.agree he) hw).bind fun ⟨_, hw'⟩ => (Outcome.entry _ _).mono fun heq =>
      ⟨fun _ => eq_of_heq (Sigma.mk.inj heq).2, hw'⟩
  | ok ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨fun hl => by simp only [Exp.denote, ha.eq he hl], hw⟩
  | err ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨fun hl => by simp only [Exp.denote, ha.eq he hl], hw⟩
  | @match_ _ _ _ _ _ _ s _ _ ℓ _ hs _ h₁ h₂ hle ih₁ ih₂ => exact Flows.sound_match_ horacle hs h₁ h₂ hle ih₁ ih₂
  | @ext _ _ _ sig args _ hin hl _ _ => exact Flows.sound_ext horacle hin hl
  | @extMut _ _ _ _ _ sig args _ _ _ hin hl _ _ hf _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog]
    obtain ⟨h1, h2⟩ := extMut_agree horacle (sig := sig) (args := args) hin hl hf he hw
    exact ih h1 h2
  | mk ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨fun hl => by simp only [Exp.denote, ha.eq he hl], hw⟩
  | mkTup ha =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨LEnv.toRL_agree (ha.agree he), hw⟩
  | mkFields ha hb =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨hb.agree (ha.agree he), hw⟩
  | @mkPair _ _ _ _ _ args _ _ ha => exact Flows.sound_mkPair args ha
  | read hp =>
    intro e₁ e₂ w₁ w₂ he hw
    exact .of _ ⟨hp.agree he, hw⟩
  | assign ha hp _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    exact ih (hp.agree he (ha.agree he)) hw
  | @case _ _ _ _ _ _ _ s sp _ _ ℓ _ hs _ h₁ h₂ hle ih₁ ih₂ => exact Flows.sound_case horacle hs h₁ h₂ hle ih₁ ih₂
  | put hp hi ha hw' _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    exact ih (hw'.agree he fun hl => by
      simp only [hp.agree he hl, hi.eq he hl, ha.eq he hl]) hw
  | take hp hi hw' _ ih =>
    intro e₁ e₂ w₁ w₂ he hw
    exact ih ⟨fun hl => by simp only [hp.agree he hl, hi.eq he hl],
      hw'.agree he fun hl => by simp only [hp.agree he hl, hi.eq he hl]⟩ hw
  | @borrowShr _ _ _ _ _ _ p _ _ _ _ _ hp _ _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    exact (ih₁ (e₁ := .cons (p.get e₁) e₁) (e₂ := .cons (p.get e₂) e₂) ⟨hp.agree he, he⟩
      hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr, he⟩ hw'
  | @borrowMut _ _ _ _ _ _ _ p _ _ _ _ _ _ hp _ hpw _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    exact (ih₁ (e₁ := .cons (p.get e₁) e₁) (e₂ := .cons (p.get e₂) e₂) ⟨hp.agree he, he⟩
      hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr.1, hpw.agree he hr.2⟩ hw'
  | @borrowMut2 _ _ _ _ _ _ _ p _ _ _ _ _ _ _ _ hp hle _ hpw _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    have hc := hle.agree (hp.agree he)
    exact (ih₁ (e₁ := .cons (p.get e₁).2 (.cons (p.get e₁).1 e₁))
      (e₂ := .cons (p.get e₂).2 (.cons (p.get e₂).1 e₂)) ⟨hc.2, hc.1, he⟩
      hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr.1, hpw.agree he hr.2⟩ hw'
  | callRefB hn ha _ hwb _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog, find_none hn, Bool.false_eq_true, ↓reduceIte,
      List.nil_append]
    exact (ih₁ (ha.agree he) hw).bind fun ⟨hr, hw'⟩ => ih₂ ⟨hr.1, hwb.agree he hr.2⟩ hw'
  | callRefE hs _ ha _ _ hwb _ ih₁ ih₂ =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog, find_some hs, ↓reduceIte]
    refine (ih₁ (ha.agree he) hw).bind fun ⟨_, hw'⟩ => (Outcome.entry _ _).bind fun heq => ?_
    have hv := eq_of_heq (Sigma.mk.inj heq).2
    exact ih₂ ⟨fun _ => by rw [hv], hwb.agree he fun _ => by rw [hv]⟩ hw'
  | guard hp =>
    intro e₁ e₂ w₁ w₂ he hw
    refine .of _ ⟨fun hl => ?_, hw⟩
    have := hp.eq he hl
    simp only [Exp.denote, Guard.denote]
    exact ite_cond_congr (by rw [this])
  | @loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinit hcr hle hcw _ hc hb hra hrc _ ihc ihb ihk =>
    intro e₁ e₂ w₁ w₂ he hw
    simp only [Exp.denote, Exp.elog]
    exact (loop_agree horacle hinit hcr hle hcw hc hb hra hrc (fun h h' => ihc h h')
      (fun h h' => ihb h h') he hw).bind fun ⟨hR', hw'⟩ => ihk ⟨hR'.1, hcw.agree he hR'.2⟩ hw'
  | sub _ hle ih =>
    intro e₁ e₂ w₁ w₂ he hw
    exact (ih he hw).mono fun ⟨hr, hw'⟩ => ⟨hle.agree hr, hw'⟩

/-- Noninterference when the two runs receive the same values from their endorsers: the results
agree under the derived label and the worlds agree for the observer. -/
theorem Flows.ni {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂)
    {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {e : Exp [] varTypes t} {r : RL L t}
    (h : Flows pol cap pc Λ e r) {e₁ e₂ : Env varTypes} {w₁ w₂ : World} (he : EnvAgree o Λ e₁ e₂)
    (hw : WAgree o pol w₁ w₂)
    (hlog : e.elog pol.endorsers oracle₁ e₁ w₁ = e.elog pol.endorsers oracle₂ e₂ w₂) :
    RL.Agree o r (e.denote oracle₁ .nil e₁ w₁).1 (e.denote oracle₂ .nil e₂ w₂).1 ∧
      WAgree o pol (e.denote oracle₁ .nil e₁ w₁).2 (e.denote oracle₂ .nil e₂ w₂).2 := by
  rcases h.sound horacle he hw with hd | ⟨_, hp⟩
  · exact absurd hlog hd.ne
  · exact hp

/-! ## Programs -/

/-- The endorse log of a program after `init` and `n` steps. -/
def _root_.Millipede.Program.elog (E : List String) (p : Program) (oracle : Oracle) : Nat → List Entry
  | 0 => p.init.elog E oracle .nil World.init
  | n + 1 => Program.elog E p oracle n ++ p.step.elog E oracle (.cons (p.run oracle n).root .nil) (p.run oracle n).world

/-- Noninterference of a program. Given flow derivations for `init`, with no variables, and
for `step`, with the root labelled `rt`, whose results have labels at most `rt`, two runs under
oracles that agree for the observer at `o` either receive different values from an endorser at the
same position of their endorse logs, or have equal endorse logs, roots that agree under `rt` and
worlds that agree for the observer, after `init` and every number of steps. -/
theorem _root_.Millipede.Program.flow_sound (p : Program)
    {rt ri rs : RL L p.State} {pc pc' : L}
    (hi : Flows pol cap pc .nil p.init ri) (hri : RL.Le ri rt)
    (hs : Flows pol cap pc' (.cons rt .nil) p.step rs) (hrs : RL.Le rs rt)
    {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂) (n : Nat) :
    Outcome (p.elog pol.endorsers oracle₁ n) (p.elog pol.endorsers oracle₂ n)
      (RL.Agree o rt (p.run oracle₁ n).root (p.run oracle₂ n).root ∧
        WAgree o pol (p.run oracle₁ n).world (p.run oracle₂ n).world) := by
  induction n with
  | zero =>
    exact ((hi.sub hri).sound horacle (e₁ := .nil) (e₂ := .nil) trivial (WAgree.refl _))
  | succ n ih =>
    exact ih.bind fun ⟨hr, hw⟩ =>
      (hs.sub hrs).sound horacle (e₁ := .cons (p.run oracle₁ n).root .nil)
        (e₂ := .cons (p.run oracle₂ n).root .nil) ⟨hr, trivial⟩ hw

/-- Noninterference of a program whose two runs receive the same values from their endorsers: the
roots agree under `rt` and the traces show the observer the same events. -/
theorem _root_.Millipede.Program.flow_ni (p : Program)
    {rt ri rs : RL L p.State} {pc pc' : L}
    (hi : Flows pol cap pc .nil p.init ri) (hri : RL.Le ri rt)
    (hs : Flows pol cap pc' (.cons rt .nil) p.step rs) (hrs : RL.Le rs rt)
    {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂) (n : Nat)
    (hlog : p.elog pol.endorsers oracle₁ n = p.elog pol.endorsers oracle₂ n) :
    RL.Agree o rt (p.run oracle₁ n).root (p.run oracle₂ n).root ∧
      (p.events oracle₁ n).filterMap (Event.view o pol) =
        (p.events oracle₂ n).filterMap (Event.view o pol) := by
  rcases p.flow_sound hi hri hs hrs horacle n with hd | ⟨_, hr, hw⟩
  · exact absurd hlog hd.ne
  · exact ⟨hr, hw.2⟩

end Millipede.Flow
