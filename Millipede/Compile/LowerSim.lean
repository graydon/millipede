module

public import Millipede.Compile.LowerInv

@[expose] public section

/-!
# The simulation predicate of the memory refinement

`MSim run s k Q prot r` says that running Flat from `s` matches the instrumented Core result `r`.
The run reaches the same world, and so the same events, with the clock advanced by exactly
`r.steps`, and it returns to the continuation `k` with the base pointer unchanged. Its final frame
and memory satisfy `Q` for `r.val`, and every protected address in `prot` keeps its byte. When the
program calls `exit`, the Flat run instead stops in the same halted world, having spent at most
`r.steps`. Every state of the run accesses memory only in the span `run.span`.

`MSoundAt run e` is the refinement property of one term in the run setting `run`: in every tail
mode the term conforms to, from every state whose frame and memory satisfy the hypotheses `MHyp`
(which place the frame and every variable's storage inside `run.span`), its lowered code satisfies
`MSim`. This module also
holds the composition lemmas `MSim.pre`, `MSim.bind` and `MSim.done`, and the lemmas about the
layout and the frame relation that the cases of the proof use. The method is described in
doc/design/compiler.md.
-/

namespace Millipede.Flat

/-- A block state for statements that do not depend on it, since `MSimAt` runs from a block state
given apart from the state. -/
def Blocks.any : Blocks := Blocks.start ⟨StackOracle.zero, fun _ => 0, ⟨0, 0, 0⟩⟩

/-- The end condition of a run from `s` simulating the Core result `r` in the block state `bl`: the
world is `r`'s and the clock at most `r`'s steps on; unless `r` halts, the run is back at the
continuation `k` with exactly `r`'s steps, the base pointer and the slots `pf` kept, `Q` of the
frame and memory, every protected byte of a reachable block of `bl` kept, and the running, suspended
and lent blocks those of `bl`. -/
def MPost {α : Type} (s : State) (bl : Blocks) (k : List Kont) (Q : α → Frame → Heap → Prop)
    (prot : Nat → Prop) (r : Out α) (pf : Nat → Prop) (s' : State) : Prop :=
  s'.world = r.world ∧ s'.clock ≤ s.clock + r.steps ∧
    (r.world.halted = true ∨
      (s'.cur = .skip ∧ s'.kont = k ∧ s'.clock = s.clock + r.steps ∧ s'.frame BP = s.frame BP ∧
        Q r.val s'.frame s'.mem ∧
        (∀ a, prot a → InLive bl a → s'.mem (UInt64.ofNat a) = s.mem (UInt64.ofNat a)) ∧
        (∀ x, FR ≤ x → pf x → s'.frame x = s.frame x) ∧
        s'.blocks.cur = bl.cur ∧ s'.blocks.saved = bl.saved ∧ s'.blocks.lent = bl.lent))

/-- The simulation predicate, described in the module doc, from the block state `bl`. It holds from
every block state with `bl`'s running, suspended and lent blocks, whatever its oracle and call count, so a
continuation proved from `bl` runs after a call, which advances only the count. `pf` marks the frame
slots from `FR` on, which hold the slot-resident variables, that the run must not change. -/
def MSimAt (run : RunSetting) (bl : Blocks) {α : Type} (s : State) (k : List Kont)
    (Q : α → Frame → Heap → Prop) (prot : Nat → Prop) (r : Out α)
    (pf : Nat → Prop := fun _ => False) : Prop :=
  ∀ bl' : Blocks, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent →
    ReachLG run { s with blocks := bl' } (MPost s bl k Q prot r pf)

theorem rd_getD (h : Heap) : ∀ (A n i : Nat), i < n → (rd h A n).getD i 0 = h (UInt64.ofNat (A + i))
  | A, n + 1, 0, _ => by simp [rd]
  | A, n + 1, i + 1, hi => by
    simp only [rd, List.getD_cons_succ]
    rw [rd_getD h (A + 1) n i (by omega)]; congr 2; omega

theorem rd_of_getD {h : Heap} {A : Nat} : ∀ {n : Nat} {B : List UInt8}, B.length = n →
    (∀ i, i < n → h (UInt64.ofNat (A + i)) = B.getD i 0) → rd h A n = B
  | 0, [], _, _ => rfl
  | n + 1, b :: B, hl, hB => by
    simp only [rd]
    have h0 := hB 0 (by omega); simp only [Nat.add_zero, List.getD_cons_zero] at h0
    rw [h0, @rd_of_getD h (A + 1) n B (by simpa using hl) fun i hi => by
      have := hB (i + 1) (by omega)
      simp only [List.getD_cons_succ] at this
      rw [← this]; congr 2; omega]
  | 0, _ :: _, hl, _ => by simp at hl
  | _ + 1, [], hl, _ => by simp at hl

/-- The first `n` bytes of a variable's value, wherever they live. -/
def rdS (h : Heap) (s : SI) : Nat → List UInt8
  | 0 => []
  | n + 1 => rdS h s n ++ [h (UInt64.ofNat (s.at n))]

@[simp] theorem rdS_length (h : Heap) (s : SI) (n : Nat) : (rdS h s n).length = n := by
  induction n <;> simp_all [rdS]

theorem rdS_getD (h : Heap) (s : SI) : ∀ (n i : Nat), i < n →
    (rdS h s n).getD i 0 = h (UInt64.ofNat (s.at i))
  | n + 1, i, hi => by
    simp only [rdS, List.getD_eq_getElem?_getD]
    by_cases hin : i < n
    · rw [List.getElem?_append_left (by simpa using hin)]
      have := rdS_getD h s n i hin
      simpa [List.getD_eq_getElem?_getD] using this
    · have : i = n := by omega
      subst this
      rw [List.getElem?_append_right (by simp)]
      simp

theorem rdS_of_getD {h : Heap} {s : SI} {n : Nat} {B : List UInt8} (hl : B.length = n)
    (hB : ∀ i, i < n → h (UInt64.ofNat (s.at i)) = B.getD i 0) : rdS h s n = B := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have e1 := rdS_getD h s n i (by simpa using h1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at e1
  simp only [Option.getD_some] at e1
  rw [e1, hB i (by simpa using h1), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

theorem rdS_congr {h h' : Heap} {s : SI} {n : Nat}
    (hm : ∀ i, i < n → h' (UInt64.ofNat (s.at i)) = h (UInt64.ofNat (s.at i))) :
    rdS h' s n = rdS h s n :=
  rdS_of_getD (by simp) fun i hi => by rw [hm i hi, rdS_getD h s n i hi]

/-- The bytes of a variable without a second piece are read at its address. -/
theorem rdS_none {s : SI} (hs : s.snd = none) (h : Heap) (n : Nat) : rdS h s n = rd h s.A n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have e1 := rdS_getD h s n i (by simpa using h1)
  have e2 := rd_getD h s.A n i (by simpa using h1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at e1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at e2
  simp only [Option.getD_some] at e1 e2
  rw [e1, e2, SI.at_none hs]

/-- An in-place component of a tail mode, the bytes `off .. off + sz` of the handed-back value
`bs`, held by a variable at location `l`. In memory, the variable's bytes are the component's. In
the frame slots from `k`, the slots hold the chunks of the component's bytes. -/
def CompAt (bs : List UInt8) (f : Frame) (h : Heap) (l : Loc) (s : SI) (off sz : Nat) : Prop :=
  match l.slot? with
  | some k => WordsAt f k (slice bs off sz) l.nw
  | none => slice bs off (s.lim sz) = rdS h s (s.lim sz)

/-- What a term in tail mode `tm` leaves in memory and in the frame. For `none` its value's bytes
are at the destination, and for `whole x` variable `x`'s bytes represent it. For `split`, some bytes
`bs` that represent it hold its first component at the destination and each in-place component where
that variable lives. For `word k` the frame slots from `k` hold it. -/
def TQ (tm : Tl) (bp d : Nat) (locs : List Loc) (S : List SI) (t : Ty) :
    t.carrier → Frame → Heap → Prop :=
  match tm with
  | .none => fun v _ h => Data.reprBytes v (rd h (bp + d) t.size)
  | .whole x => fun v _ h => Data.reprBytes v (rd h (S.getD x default).A t.size)
  | .split f0 cs => fun v f h => ∃ bs : List UInt8, Data.reprBytes v bs ∧
      slice bs 0 f0 = rd h (bp + d) f0 ∧
      ∀ c ∈ cs, CompAt bs f h (locs.getD c.1 default) (S.getD c.1 default) c.2.1 c.2.2
  | .word k => fun v f _ => WordsRel t v f k

/-- A component in memory. -/
theorem CompAt.mem {bs : List UInt8} {f : Frame} {h : Heap} {l : Loc} {s : SI} {off sz : Nat}
    (hl : l.slot? = none) :
    CompAt bs f h l s off sz ↔ slice bs off (s.lim sz) = rdS h s (s.lim sz) := by
  simp only [CompAt, hl]

/-- A tail mode fits the context. Its in-place variables are writable, so they have no hole. A word
destination `k` is a frame slot from `FR` on and at most the next free one, and the frame slots of
every variable lie wholly below `k`, or wholly from `k` on when the variable is slot-resident and
writable. Such a variable is a slot-resident binder of the term itself, dead once the value is
written. -/
def Tl.Ok (tm : Tl) (W : List Bool) (locs : List Loc) : Prop :=
  match tm with
  | .none => True
  | .whole x => W.getD x false = true
  | .split _ cs => ∀ c ∈ cs, W.getD c.1 false = true
  | .word k => FR ≤ k ∧ k ≤ FR + slotsIn locs ∧ ∀ i k', (locs.getD i default).base? = some k' →
      k' + (locs.getD i default).nw ≤ k ∨
        (k ≤ k' ∧ W.getD i false = true ∧ (locs.getD i default).isAref = false)

/-- Every variable with an extent, which is a slice view, satisfies `P`. -/
def VS (S : List SI) (P : Nat → Bool) : Prop :=
  ∀ i, (S.getD i default).ext ≠ none → P i = true

theorem VS.mono {S : List SI} {P Q : Nat → Bool} (h : VS S P) (hq : ∀ i, P i = true → Q i = true) :
    VS S Q := fun i hi => hq i (h i hi)

/-- Under a binder without an extent. -/
theorem VS.push {S : List SI} {P : Nat → Bool} (si : SI) (hsi : si.ext = none)
    (h : VS S fun i => P (i + 1)) : VS (si :: S) P := by
  intro i hi
  cases i with
  | zero => exact absurd hsi hi
  | succ i => exact h i (by simpa using hi)

/-- A view variable at the head: its own fact, and the others'. -/
theorem VS.push_view {S : List SI} {P : Nat → Bool} (si : SI) (h0 : P 0 = true)
    (h : VS S fun i => P (i + 1)) : VS (si :: S) P := by
  intro i hi
  cases i with
  | zero => exact h0
  | succ i => exact h i (by simpa using hi)

/-- Under two binders without an extent. -/
theorem VS.push2 {S : List SI} {P : Nat → Bool} (si sj : SI) (hsi : si.ext = none)
    (hsj : sj.ext = none) (h : VS S fun i => P (i + 2)) : VS (si :: sj :: S) P := by
  intro i hi
  match i, hi with
  | 0, hi => exact absurd hsi hi
  | 1, hi => exact absurd hsj hi
  | i + 2, hi => exact h i (by simpa using hi)

/-- An atom that no view-variable test rejects reads no variable with an extent. -/
theorem VS.atom {varTypes : List Ty} {t : Ty} {S : List SI} {P : Nat → Bool} (a : Atom varTypes t)
    (h : VS S P) (ha : ∀ i, P i = true → a.isVar i = false) :
    ∀ m, a = .var m → (S.getD m.idx default).ext = none := by
  intro m e
  subst e
  cases he : (S.getD m.idx default).ext with
  | none => rfl
  | some x =>
    have := ha _ (h m.idx (by rw [he]; nofun))
    simp [Atom.isVar] at this

/-- The facts about slot-resident variables: they are numbered from `FR` in binding order,
represented by the frame, never addressed by the term, and not handed back in place by its tail
mode. -/
structure SlotHyp {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (tm : Tl) (locs : List Loc) (S : List SI)
    (env : Env varTypes) (f : Frame) : Prop where
  ok : SlotsOk locs
  rel : FEnvRel f env locs S
  na : ∀ i, (locs.getD i default).isSlot = true → e.noAddr i = true ∧ i ∉ tm.vars

/-- The hypotheses under which the lowered code of `e` simulates `exec`, at one point of a run in
the frame `shape` and the block state `bl`: the term conforms to its tail mode and obeys restraint,
lawfulness, borrows and safety, the frame's layout and the destination `dest` fit below the
watermark `shape.frameBytes`, the frame and the memory the term needs above it fit in the running
block, every variable's storage is live, and the frame slots and memory represent the
environment. This is proof-only
evidence: every field is a fact about one point of a run. -/
structure MHyp (run : RunSetting) (bl : Blocks) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (tm : Tl)
    (shape : FrameShape) (dest : Nat) (env : Env varTypes) (frame : Frame) (heap : Heap) (world : World) :
    Prop where
  /-- the term can produce its value in tail mode `tm` -/
  conf : e.Conf tm = true
  /-- the tail mode fits the context: its in-place variables are writable, its word destination free
  -/
  tmOk : tm.Ok shape.writable shape.locations
  /-- the term writes only writable variables -/
  restr : e.Restr shape.writable
  /-- the term's building blocks are lawful -/
  lawful : e.Lawful
  /-- the term obeys the borrow rules -/
  frozen : e.Frozen
  /-- every access of the term avoids every variable's hole -/
  hole : HoleAv e shape.slotInfo
  /-- the variables' storage obeys the layout invariant below the watermark -/
  lay : Lay shape.frameBase shape.frameBytes varTypes shape.locations shape.slotInfo shape.writable
  /-- the destination lies below the watermark -/
  dn : dest + tm.dsz t ≤ shape.frameBytes
  /-- the destination overlaps no variable's storage -/
  away : Away shape.frameBase dest (tm.dsz t) varTypes shape.locations shape.slotInfo
  /-- the frame starts at the running block's base -/
  base : bl.cur.base.toNat = shape.frameBase
  /-- the live blocks are apart and none wraps -/
  sep : bl.Sep
  /-- slot `BP` holds the frame base -/
  bpOk : frame BP = UInt64.ofNat shape.frameBase
  /-- memory represents the values of the variables that live in memory -/
  envRel : MEnvRel heap shape.frameBase env shape.locations shape.slotInfo
  /-- the term is safe in this environment and world -/
  safe : e.safe run.oracle .nil env world
  /-- the program has not halted -/
  notHalted : world.halted = false
  /-- the frame and the memory the term needs above it fit in the running block -/
  room : shape.frameBytes + e.ownData ≤ bl.cur.size
  /-- every slice view is used only through its elements -/
  vs : VS shape.slotInfo (e.VSafe · tm)
  /-- the frame slots represent the slot-resident variables, which the term never addresses -/
  sl : SlotHyp e tm shape.locations shape.slotInfo env frame
  /-- every variable's storage is live and outside the running block's free part -/
  live : LiveS bl (shape.frameBase + shape.frameBytes) varTypes shape.slotInfo

/-- The refinement property of a term under the memory lowering: in every tail mode it conforms
to, from any state whose frame and memory satisfy the hypotheses `MHyp` at a frame `shape`, the
lowered code simulates `exec`, with every slice view used only through its elements. -/
def MSoundAt (run : RunSetting) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : Prop :=
  ∀ (tm : Tl) (shape : FrameShape) (d : Nat) (env : Env varTypes) (k : List Kont) (f : Frame)
    (h : Heap) (w : World) (c : Nat) (bl : Blocks),
    MHyp run bl e tm shape d env f h w →
    MSimAt run bl ⟨lowerM e tm (shape.code d), k, f, h, w, c, Blocks.any⟩ k
      (TQ tm shape.frameBase d shape.locations shape.slotInfo t)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable)
      (e.exec run.oracle .nil run.costModel .nil tm.hb env w) (SProt shape.locations shape.writable)

/-- The simulation `MSoundAt` asks of a term `e` in tail mode `tm` from one start state, so that a
case of the soundness proof can be a lemma that concludes it from `MHyp`. The binders are those of
`MSoundAt`, and `MSoundAt run e` unfolds to `MHyp run bl e tm shape d env f h w → MSimFrom …`. -/
def MSimFrom (run : RunSetting) (bl : Blocks) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (tm : Tl)
    (shape : FrameShape) (d : Nat) (env : Env varTypes) (k : List Kont) (f : Frame) (h : Heap)
    (w : World) (c : Nat) : Prop :=
  MSimAt run bl ⟨lowerM e tm (shape.code d), k, f, h, w, c, Blocks.any⟩ k
    (TQ tm shape.frameBase d shape.locations shape.slotInfo t)
    (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable)
    (e.exec run.oracle .nil run.costModel .nil tm.hb env w) (SProt shape.locations shape.writable)

/-- The static facts about a term `k` in the same context as a term `e₀`, which `e₀`'s hypotheses
pass on to `k` when `k` runs in `e₀`'s place. The term `k` conforms to `e₀`'s tail mode, avoids
every loan that `e₀` avoids and needs no more memory than `e₀`. When the last three fields are left
out, they are proved by unfolding `e₀`'s constructor. -/
structure SubOk {varTypes : List Ty} {u : Ty} (e₀ k : Exp [] varTypes u) (tm : Tl) (W : List Bool) : Prop where
  conf : k.Conf tm = true
  restr : k.Restr W
  lawful : k.Lawful
  frozen : k.Frozen
  avoids : ∀ i l, e₀.Avoids i l → k.Avoids i l
  vsafe : ∀ i, e₀.VSafe i tm = true → k.VSafe i tm = true := by
    intro i h; simp only [Exp.VSafe, Bool.and_eq_true] at h; simp_all
  noAddr : ∀ i, e₀.noAddr i = true → k.noAddr i = true := by
    intro i h; simp only [Exp.noAddr, Bool.and_eq_true] at h; simp_all
  mem : k.ownData ≤ e₀.ownData := by simp only [Exp.ownData]; omega

/-- The static facts about a term `k` under one more binder than a term `e₀`, as for the arm of a
`match` or the continuation of a `let`, which `e₀`'s hypotheses pass on to `k`. When the last
two fields are left out, they are proved by unfolding `e₀`'s constructor. -/
structure ArmOk {varTypes : List Ty} {s u : Ty} (e₀ : Exp [] varTypes u) (k : Exp [] (s :: varTypes) u) (tm : Tl)
    (W : List Bool) : Prop where
  conf : k.Conf tm.up = true
  restr : k.Restr (true :: W)
  lawful : k.Lawful
  frozen : k.Frozen
  avoids : ∀ i l, e₀.Avoids i l → k.Avoids (i + 1) l
  vsafe : ∀ i, e₀.VSafe i tm = true → k.VSafe (i + 1) tm.up = true := by
    intro i h; simp only [Exp.VSafe, Bool.and_eq_true] at h; simp_all
  noAddr : ∀ i, e₀.noAddr i = true → k.noAddr (i + 1) = true := by
    intro i h; simp only [Exp.noAddr, Bool.and_eq_true] at h; simp_all

/-- A term's refinement property, used on one bundle of hypotheses at the frame `shape`: from the
state the hypotheses describe, the term's lowered code simulates `exec`. -/
theorem MSoundAt.app {run : RunSetting} {varTypes : List Ty} {t : Ty} {e : Exp [] varTypes t}
    (ih : MSoundAt run e) {bl : Blocks} {tm : Tl} {shape : FrameShape} {d : Nat}
    {env : Env varTypes} {f : Frame} {h : Heap} {w : World} (H : MHyp run bl e tm shape d env f h w)
    (k : List Kont) (c : Nat) :
    MSimAt run bl ⟨lowerM e tm (shape.code d), k, f, h, w, c, Blocks.any⟩ k
      (TQ tm shape.frameBase d shape.locations shape.slotInfo t)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable)
      (e.exec run.oracle .nil run.costModel .nil tm.hb env w) (SProt shape.locations shape.writable) :=
  ih _ _ _ _ k _ _ _ c _ H

section
variable {bl : Blocks}

variable {run : RunSetting} {varTypes : List Ty} {t : Ty} {e : Exp [] varTypes t} {tm : Tl}
  {shape : FrameShape} {dest : Nat} {env : Env varTypes} {frame : Frame} {heap : Heap} {world : World}

/-- The frame and the memory the term needs above it do not wrap around `2^64`. -/
theorem MHyp.size (H : MHyp run bl e tm shape dest env frame heap world) :
    shape.frameBase + shape.frameBytes + e.ownData ≤ UInt64.size := by
  have := H.sep.2 bl.cur List.mem_cons_self; have := H.room; have := H.base
  simp only [UInt64.size]; omega

/-- The frame does not wrap around `2^64`. -/
theorem MHyp.noWrap (H : MHyp run bl e tm shape dest env frame heap world) :
    shape.frameBase + shape.frameBytes ≤ UInt64.size := by
  have := H.size; omega



/-- The frame lies in the running block. -/
theorem MHyp.inSpan (H : MHyp run bl e tm shape dest env frame heap world) :
    bl.Covers shape.frameBase (shape.frameBase + shape.frameBytes) := by
  have := H.room; have := H.base; exact Blocks.Covers.cur (by omega) (by omega)

/-- The first `m` bytes of the running block, for `m` at most its size, are covered and do not
wrap around `2^64`. -/
theorem MHyp.cov (H : MHyp run bl e tm shape dest env frame heap world) {m : Nat}
    (hm : m ≤ bl.cur.size) :
    bl.Covers shape.frameBase (shape.frameBase + m) ∧ shape.frameBase + m ≤ UInt64.size := by
  have := H.sep.2 bl.cur List.mem_cons_self; have := H.base
  exact ⟨Blocks.Covers.cur (by omega) (by omega), by simp only [UInt64.size]; omega⟩

/-- In tail mode `none` the destination holds the whole value and lies below the watermark. -/
theorem MHyp.dn0 {e : Exp [] varTypes t} (H : MHyp run bl e .none shape dest env frame heap world) :
    dest + t.size ≤ shape.frameBytes :=
  H.dn

/-- In tail mode `none` the destination's bytes overlap no variable's storage. -/
theorem MHyp.away0 {e : Exp [] varTypes t} (H : MHyp run bl e .none shape dest env frame heap world) :
    Away shape.frameBase dest t.size varTypes shape.locations shape.slotInfo :=
  H.away

/-- The frame lies in memory as the layout invariant says, in the running block. -/
theorem MHyp.layout (H : MHyp run bl e tm shape dest env frame heap world) :
    FrameLayout bl varTypes shape :=
  { lay := H.lay, base := H.base, fits := by have := H.room; omega, sep := H.sep, live := H.live }

end


/-- One chunk: the word of the first eight bytes, or fewer. -/
theorem wordsAt_one {f : Frame} {k : Nat} {B : List UInt8} (hB : B.length ≤ 8) :
    WordsAt f k B 1 ↔ f k = decodeLE B := by
  simp [WordsAt, List.take_of_length_le hB]

/-- The slot of a one-word value: `WordsRel` is `WordRel` of the slot. -/
theorem wordsRel_one {t : Ty} {v : t.carrier} {f : Frame} {k : Nat} (h1 : t.slotN = 1) :
    WordsRel t v f k ↔ WordRel t v (f k) := by
  have hle : t.size ≤ 8 := by unfold Ty.slotN at h1; omega
  constructor
  · rintro ⟨B, hB, hw⟩
    rw [h1, wordsAt_one (by rw [Data.reprBytes_length hB]; exact hle)] at hw
    exact ⟨B, hB, hw.symm⟩
  · rintro ⟨B, hB, hw⟩
    exact ⟨B, hB, by rw [h1, wordsAt_one (by rw [Data.reprBytes_length hB]; exact hle)]; exact hw.symm⟩

section
variable {run : RunSetting} {bl : Blocks} {α β : Type} {pf : Nat → Prop}

theorem MSimAt.of_eq {s : State} {k : List Kont} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop}
    {r r' : Out α} (h : MSimAt run bl s k Q prot r pf) (hv : r'.val = r.val) (hw : r'.world = r.world)
    (hs : r'.steps = r.steps) : MSimAt run bl s k Q prot r' pf := by
  intro bl' hc hs' hln
  refine (h bl' hc hs' hln).mono fun s' ⟨h2, h3, h4⟩ => ⟨hw ▸ h2, hs ▸ h3, ?_⟩
  rw [hw, hs, hv]; exact h4

theorem MSimAt.weaken {s : State} {k : List Kont} {Q : α → Frame → Heap → Prop}
    {prot prot' : Nat → Prop}
    {pf' : Nat → Prop} {r : Out α} (h : MSimAt run bl s k Q prot r pf) (hp : ∀ a, prot' a → prot a)
    (hpf : ∀ x, pf' x → pf x := by first | exact fun _ h => h | exact fun _ h => h.elim) :
    MSimAt run bl s k Q prot' r pf' := by
  intro bl' hc hs hln
  refine (h bl' hc hs hln).mono fun s' ⟨h2, h3, h4⟩ => ⟨h2, h3, ?_⟩
  rcases h4 with h | ⟨a, b, c, d, e, g, g', gc, gs, gl⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, c, d, e, fun x hx hl => g x (hp x hx) hl, fun x hx hp => g' x hx (hpf x hp),
      gc, gs, gl⟩

theorem MSimAt.post {s : State} {k : List Kont} {Q Q' : α → Frame → Heap → Prop}
    {prot : Nat → Prop} {r : Out α} (h : MSimAt run bl s k Q prot r pf)
    (hq : ∀ f m, Q r.val f m →
      (∀ a, prot a → InLive bl a → m (UInt64.ofNat a) = s.mem (UInt64.ofNat a)) → Q' r.val f m) :
    MSimAt run bl s k Q' prot r pf := by
  intro bl' hc hs hln
  refine (h bl' hc hs hln).mono fun s' ⟨h2, h3, h4⟩ => ⟨h2, h3, ?_⟩
  rcases h4 with h | ⟨a, b, c, d, e, g, g', gc, gs, gl⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, c, d, hq _ _ e g, g, g', gc, gs, gl⟩

/-- A prefix that reaches `s₀` without changing the block state, charging `δ`, keeping the base
pointer and the protected slots, and changing no protected byte of a live block. -/
theorem MSimAt.preK {s s₀ : State} {δ : Nat} {k : List Kont} {Q : α → Frame → Heap → Prop}
    {prot : Nat → Prop} {r : Out α} (h : MSimAt run bl s₀ k Q prot r pf)
    (hr : ∀ bl' : Blocks, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent →
      ReachL run { s with blocks := bl' } { s₀ with blocks := bl' })
    (hc : s₀.clock = s.clock + δ) (hf : s₀.frame BP = s.frame BP)
    (hm : ∀ a, prot a → InLive bl a → s₀.mem (UInt64.ofNat a) = s.mem (UInt64.ofNat a))
    (hfk : ∀ x, FR ≤ x → pf x → s₀.frame x = s.frame x) :
    MSimAt run bl s k Q prot ⟨r.val, r.world, δ + r.steps⟩ pf := by
  intro bl' hbc hbs hbln
  refine ReachLG.bind (hr bl' hbc hbs hbln) fun _ e => e ▸ (h bl' hbc hbs hbln).mono ?_
  rintro s' ⟨h2, h3, h4⟩
  refine ⟨h2, by simp only at h3 ⊢; omega, ?_⟩
  rcases h4 with h | ⟨a, b, cl, d', e, g, g', gc, gs, gl⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, by simp only; omega, d'.trans hf, e,
      fun x hx hl => (g x hx hl).trans (hm x hx hl), fun x hx hp => (g' x hx hp).trans (hfk x hx hp),
      gc, gs, gl⟩

/-- Sequencing into an arbitrary continuation: run `s` until it is back at `.seq c₂ :: K`, then
run `c₂` from `K` to the final continuation `k`. `c₂` starts in a frame whose protected slots `pf₁`
are the original ones, from a block state with `bl`'s running and suspended blocks. -/
theorem MSimAt.bindKF {s : State} {K k : List Kont} {c₂ : Stmt} {Q₁ : α → Frame → Heap → Prop}
    {Q : β → Frame → Heap → Prop} {prot prot₁ prot₂ : Nat → Prop} {pf₁ pf₂ : Nat → Prop}
    {r₁ : Out α}
    {r₂ : Out β}
    (h₁ : MSimAt run bl s (.seq c₂ :: K) Q₁ prot₁ r₁ pf₁)
    (hhalt : r₁.world.halted = true → r₂.world = r₁.world)
    (hp : ∀ a, prot a → prot₁ a ∧ prot₂ a)
    (hpf : ∀ x, pf x → pf₁ x ∧ pf₂ x)
    (h₂ : ∀ f₁ m₁, f₁ BP = s.frame BP → (∀ x, FR ≤ x → pf₁ x → f₁ x = s.frame x) →
      Q₁ r₁.val f₁ m₁ →
      (∀ a, prot₁ a → InLive bl a → m₁ (UInt64.ofNat a) = s.mem (UInt64.ofNat a)) →
      r₁.world.halted = false →
      MSimAt run bl ⟨c₂, K, f₁, m₁, r₁.world, s.clock + r₁.steps, Blocks.any⟩ k Q prot₂ r₂ pf₂) :
    MSimAt run bl s k Q prot ⟨r₂.val, r₂.world, r₁.steps + r₂.steps⟩ pf := by
  intro bl' hbc hbs hbln
  refine ReachLG.bind (h₁ bl' hbc hbs hbln) ?_
  rintro ⟨cur, kont, f₁, m₁, w₁, c₁, bl₁⟩ ⟨hw₁, hc₁, h4⟩
  cases hh : r₁.world.halted with
  | true =>
    refine ReachLG.refl ⟨by simp only at hw₁ ⊢; rw [hhalt hh]; exact hw₁, by simp only at hc₁ ⊢; omega, ?_⟩
    left; simp only; rw [hhalt hh]; exact hh
  | false =>
    rcases h4 with h | ⟨hcur, hk, hcl, hf, hv, hm, hfk, hbc₁, hbs₁, hbln₁⟩
    · rw [hh] at h; cases h
    simp only at hcur hk hcl hf hv hm hw₁ hfk hbc₁ hbs₁ hbln₁
    subst hcur hk hcl hw₁
    -- the `seq` frame returns to `c₂`, which runs from the first part's end
    refine ReachLG.step' hh ?_
    refine (h₂ f₁ m₁ hf hfk hv hm hh bl₁ hbc₁ hbs₁ hbln₁).mono ?_
    rintro s₂ ⟨hw₂, hc₂, h5⟩
    refine ⟨hw₂, by simp only at hc₂ ⊢; omega, ?_⟩
    rcases h5 with h | ⟨a, b, cl, d', e, g, g', gc, gs, gl⟩
    · exact Or.inl h
    · refine Or.inr ⟨a, b, by simp only at cl ⊢; omega, d'.trans hf, e, fun x hx hl => ?_,
        fun x hx hp => ?_, gc, gs, gl⟩
      · exact (g x (hp x hx).2 hl).trans (hm x (hp x hx).1 hl)
      · exact (g' x hx (hpf x hp).2).trans (hfk x hx (hpf x hp).1)

/-- Sequencing into an arbitrary continuation, where the second part needs no frame facts. -/
theorem MSimAt.bindK {s : State} {K k : List Kont} {c₂ : Stmt} {Q₁ : α → Frame → Heap → Prop}
    {Q : β → Frame → Heap → Prop} {prot prot₁ prot₂ : Nat → Prop} {pf₁ pf₂ : Nat → Prop}
    {r₁ : Out α}
    {r₂ : Out β}
    (h₁ : MSimAt run bl s (.seq c₂ :: K) Q₁ prot₁ r₁ pf₁)
    (hhalt : r₁.world.halted = true → r₂.world = r₁.world)
    (hp : ∀ a, prot a → prot₁ a ∧ prot₂ a)
    (h₂ : ∀ f₁ m₁, f₁ BP = s.frame BP → Q₁ r₁.val f₁ m₁ →
      (∀ a, prot₁ a → InLive bl a → m₁ (UInt64.ofNat a) = s.mem (UInt64.ofNat a)) →
      r₁.world.halted = false →
      MSimAt run bl ⟨c₂, K, f₁, m₁, r₁.world, s.clock + r₁.steps, Blocks.any⟩ k Q prot₂ r₂ pf₂)
    (hpf : ∀ x, pf x → pf₁ x ∧ pf₂ x := by
      first | exact fun _ h => h.elim | exact fun _ h => ⟨h, h⟩) :
    MSimAt run bl s k Q prot ⟨r₂.val, r₂.world, r₁.steps + r₂.steps⟩ pf :=
  MSimAt.bindKF h₁ hhalt hp hpf fun f₁ m₁ hf _ => h₂ f₁ m₁ hf

/-- Sequencing: run `s` until it is back at `.seq c₂ :: k`, then run `c₂`. -/
theorem MSimAt.bind {s : State} {k : List Kont} {c₂ : Stmt} {Q₁ : α → Frame → Heap → Prop}
    {Q : β → Frame → Heap → Prop} {prot prot₁ prot₂ : Nat → Prop} {pf₁ pf₂ : Nat → Prop}
    {r₁ : Out α}
    {r₂ : Out β}
    (h₁ : MSimAt run bl s (.seq c₂ :: k) Q₁ prot₁ r₁ pf₁)
    (hhalt : r₁.world.halted = true → r₂.world = r₁.world)
    (hp : ∀ a, prot a → prot₁ a ∧ prot₂ a)
    (h₂ : ∀ f₁ m₁, f₁ BP = s.frame BP → Q₁ r₁.val f₁ m₁ →
      (∀ a, prot₁ a → InLive bl a → m₁ (UInt64.ofNat a) = s.mem (UInt64.ofNat a)) →
      r₁.world.halted = false →
      MSimAt run bl ⟨c₂, k, f₁, m₁, r₁.world, s.clock + r₁.steps, Blocks.any⟩ k Q prot₂ r₂ pf₂)
    (hpf : ∀ x, pf x → pf₁ x ∧ pf₂ x := by
      first | exact fun _ h => h.elim | exact fun _ h => ⟨h, h⟩) :
    MSimAt run bl s k Q prot ⟨r₂.val, r₂.world, r₁.steps + r₂.steps⟩ pf :=
  MSimAt.bindK h₁ hhalt hp h₂ hpf

/-- Sequencing, with the second part starting in a frame whose protected slots are the original
ones. -/
theorem MSimAt.bindF {s : State} {k : List Kont} {c₂ : Stmt} {Q₁ : α → Frame → Heap → Prop}
    {Q : β → Frame → Heap → Prop} {prot prot₁ prot₂ : Nat → Prop} {pf₁ pf₂ : Nat → Prop}
    {r₁ : Out α}
    {r₂ : Out β}
    (h₁ : MSimAt run bl s (.seq c₂ :: k) Q₁ prot₁ r₁ pf₁)
    (hhalt : r₁.world.halted = true → r₂.world = r₁.world)
    (hp : ∀ a, prot a → prot₁ a ∧ prot₂ a)
    (hpf : ∀ x, pf x → pf₁ x ∧ pf₂ x)
    (h₂ : ∀ f₁ m₁, f₁ BP = s.frame BP → (∀ x, FR ≤ x → pf₁ x → f₁ x = s.frame x) →
      Q₁ r₁.val f₁ m₁ →
      (∀ a, prot₁ a → InLive bl a → m₁ (UInt64.ofNat a) = s.mem (UInt64.ofNat a)) →
      r₁.world.halted = false →
      MSimAt run bl ⟨c₂, k, f₁, m₁, r₁.world, s.clock + r₁.steps, Blocks.any⟩ k Q prot₂ r₂ pf₂) :
    MSimAt run bl s k Q prot ⟨r₂.val, r₂.world, r₁.steps + r₂.steps⟩ pf :=
  MSimAt.bindKF h₁ hhalt hp hpf h₂

/-- Entering and returning from a call whose callee has a block of `data` bytes and whose code
starts with `.block BP`. The call fills the callee's block and pushes it, and `.block BP` puts the
block's base in `BP`, so the callee's simulation is required from every pushed block state whose
live blocks are apart, with that base in `BP` and the heap the fill leaves; its postcondition and protected
set may depend on the caller's block state, since the callee's base does. A caller byte that is
protected and in a live block survives the fill, because the pushed blocks are apart, and the
callee's run, because it is protected and live in the callee too (`callee_prot` gives `hp`). The
return pops back to the caller's live blocks, from which the continuation `c₂` runs. -/
theorem MSimAt.call_step_sep {α β : Type} {name : String} {fr mem : Nat} {body : Stmt}
    {ret : List Operand} {ops : List Operand} {dst data : Nat} {k : List Kont} {c₂ : Stmt}
    {f : Frame} {h : Heap} {w : World} {cl : Nat}
    {Q₁ : Blocks → α → Frame → Heap → Prop} {Q : β → Frame → Heap → Prop}
    {prot₁ : Blocks → Nat → Prop} {prot prot₂ pf₁ pf : Nat → Prop} {r₁ : Out α} {r₂ : Out β}
    (hw : w.halted = false)
    (hnh : run.callHook ⟨name, fr, mem, .seq (.block BP) body, ret⟩ = none)
    (h₁ : ∀ bl' : Blocks, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent → (bl'.push data).Sep →
      MSimAt run (bl'.push data) ⟨body, .ret ret dst f :: .seq c₂ :: k,
        (Frame.ofList (ops.map (Operand.eval f))).set BP (bl'.push data).cur.base,
        bl'.enterHeap h data, w, cl, Blocks.any⟩
        (.ret ret dst f :: .seq c₂ :: k) (Q₁ bl') (prot₁ bl') r₁ pf₁)
    (hhalt : r₁.world.halted = true → r₂.world = r₁.world)
    (hp : ∀ (bl' : Blocks) a, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent → (bl'.push data).Sep →
      prot a → InLive bl' a → prot₁ bl' a ∧ prot₂ a)
    (hbp : ∀ f₁ : Frame, (f.writes dst (ret.map (Operand.eval f₁))) BP = f BP)
    (hpf : ∀ (f₁ : Frame) x, FR ≤ x → pf x → (f.writes dst (ret.map (Operand.eval f₁))) x = f x)
    (h₂ : ∀ (bl' : Blocks) f₁ m₁, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent → (bl'.push data).Sep →
      Q₁ bl' r₁.val f₁ m₁ →
      (∀ a, prot₁ bl' a → InLive bl' a → m₁ (UInt64.ofNat a) = h (UInt64.ofNat a)) →
      r₁.world.halted = false →
      MSimAt run bl ⟨c₂, k, f.writes dst (ret.map (Operand.eval f₁)), m₁, r₁.world,
        cl + r₁.steps, Blocks.any⟩ k Q prot₂ r₂ pf) :
    MSimAt run bl ⟨.seq (.call name fr mem (.seq (.block BP) body) ret ops dst data) c₂, k, f, h, w,
      cl, Blocks.any⟩ k Q prot ⟨r₂.val, r₂.world, r₁.steps + r₂.steps⟩ pf := by
  intro bl' hbc hbs hbln
  -- the entry: the call fills the callee's block and pushes it, and `.block BP` sets `BP`
  have hent : ReachLG run
      { (⟨.seq (.call name fr mem (.seq (.block BP) body) ret ops dst data) c₂, k, f, h, w, cl,
          Blocks.any⟩ : State) with blocks := bl' }
      (· = ⟨body, .ret ret dst f :: .seq c₂ :: k,
        (Frame.ofList (ops.map (Operand.eval f))).set BP (bl'.push data).cur.base,
        bl'.enterHeap h data, w, cl, bl'.push data⟩) :=
    ReachLG.step' hw (by
      simp only [exec1]; exact ReachLG.step' hw (by
        simp only [exec1]; exact ReachLG.step' hw (by
          simp only [exec1]; exact ReachLG.step' hw (by
            simp only [exec1]; exact ReachLG.step' hw (by
              simp only [exec1]; exact ReachLG.refl rfl)))) trivial hnh)
  refine hent.bind ?_
  rintro _ rfl
  refine ReachLG.withSep fun hsep => ?_
  have hsep : (bl'.push data).Sep := hsep
  -- the callee's run
  refine ReachLG.bind (h₁ bl' hbc hbs hbln hsep _ rfl rfl rfl) ?_
  rintro ⟨cur, kont, f₁, m₁, w₁, c₁, bl₁⟩ ⟨hw₁, hc₁, h4⟩
  simp only at hw₁ hc₁ h4
  cases hh : r₁.world.halted with
  | true =>
    refine ReachLG.refl ⟨by simp only; rw [hhalt hh]; exact hw₁, by simp only; omega, ?_⟩
    left; simp only; rw [hhalt hh]; exact hh
  | false =>
    rcases h4 with h | ⟨hcur, hk, hcl, -, hv, hm, -, hbc₁, hbs₁, hbln₁⟩
    · rw [hh] at h; cases h
    subst hcur hk hcl hw₁
    -- the return pops back to the caller's live blocks
    have hpc : bl₁.pop.cur = bl.cur ∧ bl₁.pop.saved = bl.saved ∧ bl₁.pop.lent = bl.lent := by
      simp [Blocks.pop, hbs₁, hbln₁, Blocks.push, hbc, hbs, hbln]
    have hm₁ : ∀ a, prot₁ bl' a → InLive bl' a → m₁ (UInt64.ofNat a) = h (UInt64.ofNat a) :=
      fun a hpa hl => (hm a hpa (hl.push data)).trans (enterHeap_live h hsep hl)
    -- the continuation
    have hcont := (h₂ bl' f₁ m₁ hbc hbs hbln hsep hv hm₁ hh bl₁.pop hpc.1 hpc.2.1 hpc.2.2).mono (Q := MPost
      ⟨.seq (.call name fr mem (.seq (.block BP) body) ret ops dst data) c₂, k, f, h, w, cl, Blocks.any⟩
      bl k Q prot
      ⟨r₂.val, r₂.world, r₁.steps + r₂.steps⟩ pf) (by
      rintro s₂ ⟨hw₂, hc₂, h5⟩
      refine ⟨hw₂, by simp only at hc₂ ⊢; omega, ?_⟩
      rcases h5 with h | ⟨a, b, cl', d', e, g, g', gc, gs, gl⟩
      · exact Or.inl h
      · refine Or.inr ⟨a, b, by simp only at cl' ⊢; omega, d'.trans (hbp f₁), e,
          fun x hx hl => ?_, fun x hx hp' => (g' x hx hp').trans (hpf f₁ x hx hp'),
          gc, gs, gl⟩
        have hl' : InLive bl' x := hl.congr hbc hbs hbln
        have hpx := hp bl' x hbc hbs hbln hsep hx hl'
        exact (g x hpx.2 hl).trans (hm₁ x hpx.1 hl'))
    exact ReachLG.step' hh (by
      simp only [exec1]; exact ReachLG.step' hh (by simp only [exec1]; exact hcont))

/-- Code with no subterm that reaches `f'` and `h'`, writing no protected frame slot. -/
theorem MSimAt.reaches_done {st : Stmt} {k : List Kont} {f f' : Frame} {h h' : Heap} {w : World}
    {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α} (hw : w.halted = false)
    (hr : Reaches run bl st f h f' h') (hrw : r.world = w) (hrs : r.steps = 0) (hf : f' BP = f BP)
    (hv : Q r.val f' h') (hm : ∀ a, prot a → InLive bl a → h' (UInt64.ofNat a) = h (UInt64.ofNat a))
    (hk : ∀ x, FR ≤ x → pf x → f' x = f x) :
    MSimAt run bl ⟨st, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  fun bl' hc hs hln => (hr bl' hc hs hln k w c hw).mono fun _ e => e ▸ ⟨hrw.symm, by simp [hrs],
    Or.inr ⟨rfl, rfl, by simp [hrs], hf, hv, hm, hk, hc, hs, hln⟩⟩

/-- Code with no subterm runs, and the Core step charges nothing more. -/
theorem MSimAt.done {st : Stmt} {k : List Kont} {f f' : Frame} {h h' : Heap} {w : World} {c : Nat}
    {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α} (hw : w.halted = false)
    (hr : Runs run bl st f h f' h')
    (hrw : r.world = w) (hrs : r.steps = 0) (hf : f' BP = f BP) (hv : Q r.val f' h')
    (hm : ∀ a, prot a → InLive bl a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) :
    MSimAt run bl ⟨st, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  MSimAt.reaches_done hw hr.run hrw hrs hf hv hm fun x hx _ => hr.keep x hx

/-- A tick, then `rest`. -/
theorem MSimAt.tick {t : Tick} {rest : Stmt} {k : List Kont} {f : Frame} {h : Heap} {w : World}
    {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α} (hw : w.halted = false)
    (hrest : MSimAt run bl ⟨rest, k, f, h, w, c + t.cost run.costModel, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨.seq (.tick t) rest, k, f, h, w, c, Blocks.any⟩ k Q prot
      ⟨r.val, r.world, t.cost run.costModel + r.steps⟩ pf :=
  MSimAt.preK (s₀ := ⟨rest, k, f, h, w, c + t.cost run.costModel, Blocks.any⟩) hrest
    (fun _ _ _ _ => ReachL.step' hw (by simp only [exec1]; exact ReachL.step' hw (by
      simp only [exec1]; exact ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _))))
    rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- A tick-free prefix `a` that reaches `f₁` and `h₁` and changes no protected slot, then `b`. -/
theorem MSimAt.reach {a b : Stmt} {k : List Kont} {f f₁ : Frame} {h h₁ : Heap} {w : World}
    {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α} (hw : w.halted = false)
    (ha : Reaches run bl a f h f₁ h₁) (hf : f₁ BP = f BP)
    (hm : ∀ x, prot x → InLive bl x → h₁ (UInt64.ofNat x) = h (UInt64.ofNat x))
    (hk : ∀ x, FR ≤ x → pf x → f₁ x = f x)
    (hb : MSimAt run bl ⟨b, k, f₁, h₁, w, c, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨.seq a b, k, f, h, w, c, Blocks.any⟩ k Q prot r pf := by
  have hr : ∀ bl' : Blocks, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent →
      ReachL run ⟨.seq a b, k, f, h, w, c, bl'⟩ ⟨b, k, f₁, h₁, w, c, bl'⟩ := fun bl' hc hs hln =>
    ReachL.step' hw (by
      simp only [exec1]
      exact (ha bl' hc hs hln (.seq b :: k) w c hw).trans
        (ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _)))
  have := MSimAt.preK (s := ⟨.seq a b, k, f, h, w, c, Blocks.any⟩)
    (s₀ := ⟨b, k, f₁, h₁, w, c, Blocks.any⟩) (δ := 0) hb hr rfl hf hm hk
  exact this.of_eq rfl rfl (by simp)

/-- A tick-free prefix `a` that `Runs`, then `b`. -/
theorem MSimAt.runs {a b : Stmt} {k : List Kont} {f f₁ : Frame} {h h₁ : Heap} {w : World}
    {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α} (hw : w.halted = false)
    (ha : Runs run bl a f h f₁ h₁) (hf : f₁ BP = f BP)
    (hm : ∀ x, prot x → InLive bl x → h₁ (UInt64.ofNat x) = h (UInt64.ofNat x))
    (hb : MSimAt run bl ⟨b, k, f₁, h₁, w, c, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨.seq a b, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  MSimAt.reach hw ha.run hf hm (fun x hx _ => ha.keep x hx) hb

theorem MSimAt.seq_intro {c₁ c₂ : Stmt} {k : List Kont} {f : Frame} {h : Heap}
    {w : World} {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α}
    (hw : w.halted = false)
    (h₁ : MSimAt run bl ⟨c₁, .seq c₂ :: k, f, h, w, c, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨.seq c₁ c₂, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  (MSimAt.preK (s := ⟨.seq c₁ c₂, k, f, h, w, c, Blocks.any⟩)
    (s₀ := ⟨c₁, .seq c₂ :: k, f, h, w, c, Blocks.any⟩) (δ := 0) h₁
    (fun _ _ _ _ => ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _)) rfl rfl
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).of_eq rfl rfl (by simp)

theorem MSimAt.ite {o : Operand} {t e : Stmt} {k : List Kont} {f : Frame}
    {h : Heap} {w : World} {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α}
    (hw : w.halted = false)
    (hb : MSimAt run bl ⟨if o.eval f = 0 then e else t, k, f, h, w, c, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨.ite o t e, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  (MSimAt.preK (s := ⟨.ite o t e, k, f, h, w, c, Blocks.any⟩)
    (s₀ := ⟨if o.eval f = 0 then e else t, k, f, h, w, c, Blocks.any⟩) (δ := 0) hb
    (fun _ _ _ _ => ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _)) rfl rfl
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).of_eq rfl rfl (by simp)

/-- The `then` arm of a Flat `ite`. -/
theorem MSimAt.ite_t {o : Operand} {t e : Stmt} {k : List Kont} {f : Frame}
    {h : Heap} {w : World} {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α}
    (hw : w.halted = false) (ho : o.eval f ≠ 0)
    (hb : MSimAt run bl ⟨t, k, f, h, w, c, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨.ite o t e, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  MSimAt.ite hw (by simpa [ho] using hb)

/-- The `else` arm of a Flat `ite`. -/
theorem MSimAt.ite_e {o : Operand} {t e : Stmt} {k : List Kont} {f : Frame}
    {h : Heap} {w : World} {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out α}
    (hw : w.halted = false) (ho : o.eval f = 0)
    (hb : MSimAt run bl ⟨e, k, f, h, w, c, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨.ite o t e, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  MSimAt.ite hw (by simpa [ho] using hb)

/-- A tick, then code that computes a value into the slots from `K`, as in tail mode `word K`. It
reaches a frame `f'` that holds the value from `K` and keeps the slots from `FR` up to `K`, which
are those of the protected variables, and the memory is unchanged. -/
theorem MSimAt.tick_word {t : Tick} {X : Stmt} {k : List Kont} {f f' : Frame} {h : Heap} {w : World}
    {c K : Nat} {T : Ty} {r : Out T.carrier} {bp d : Nat} {locs : List Loc}
    {S : List SI} {prot : Nat → Prop} (hw : w.halted = false)
    (hX : Reaches run bl X f h f' h) (hrw : r.world = w) (hrs : r.steps = t.cost run.costModel)
    (hf : f' BP = f BP) (hfk : ∀ x, FR ≤ x → x < K → f' x = f x) (hv : WordsRel T r.val f' K)
    (hpf : ∀ x, pf x → x < K) :
    MSimAt run bl ⟨.seq (.tick t) X, k, f, h, w, c, Blocks.any⟩ k (TQ (.word K) bp d locs S T)
      prot r pf :=
  (MSimAt.tick (r := ⟨r.val, r.world, 0⟩) hw (MSimAt.reaches_done hw hX (by rw [hrw]) rfl hf hv
    (fun _ _ _ => rfl) (fun x hx hp => hfk x hx (hpf x hp)))).of_eq rfl rfl (by simp [hrs])

/-- A tick, then tick-free code producing the result. -/
theorem MSimAt.tick_done {t : Tick} {rest : Stmt} {k : List Kont} {f f' : Frame}
    {h h' : Heap} {w : World} {c : Nat} {Q : α → Frame → Heap → Prop} {prot : Nat → Prop}
    {r : Out α}
    (hw : w.halted = false)
    (hr : Runs run bl rest f h f' h') (hrw : r.world = w) (hrs : r.steps = t.cost run.costModel)
    (hf : f' BP = f BP) (hv : Q r.val f' h')
    (hm : ∀ a, prot a → InLive bl a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) :
    MSimAt run bl ⟨.seq (.tick t) rest, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  (MSimAt.tick (r := ⟨r.val, r.world, 0⟩) hw (MSimAt.done hw hr (by rw [hrw]) rfl hf hv hm)).of_eq
    rfl rfl (by simp [hrs])

end

/-! ## Lists of variables -/

theorem headD_eq_getD (W : List Bool) : W.headD false = W.getD 0 false := by cases W <;> rfl

theorem tail_getD (W : List Bool) (i : Nat) : W.tail.getD i false = W.getD (i + 1) false := by
  cases W <;> simp

theorem noW_headD (W : List Bool) : (noW W).headD false = false := by
  rw [headD_eq_getD]; exact noW_getD W 0

theorem noW_tail (W : List Bool) : (noW W).tail = noW W.tail := by cases W <;> rfl

/-! ## Layout lemmas -/

section Layout
variable {bp n : Nat}

theorem Compat.symm {t t' : Ty} {l l' : Loc} {s s' : SI} {w w' : Bool}
    (h : Compat bp t l s w t' l' s' w') : Compat bp t' l' s' w' t l s w :=
  ⟨h.1.imp (fun e => by unfold Disj at *; omega) Loc.Alias.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

theorem CompatAll.get {t : Ty} {l : Loc} {s : SI} {w : Bool} {t' : Ty} :
    ∀ {ts : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} (m : Mem t' ts),
    CompatAll bp t l s w ts locs S W → locs.length = ts.length → S.length = ts.length →
    Compat bp t l s w t' (locs.getD m.idx default) (S.getD m.idx default) (W.getD m.idx false)
  | _ :: _, _ :: _, _ :: _, W, .here, h, _, _ => by
    show Compat _ _ _ _ _ _ _ _ (W.getD 0 false); rw [← headD_eq_getD]; exact h.1
  | _ :: _, _ :: _, _ :: _, W, .there m, h, hρ, hS => by
    have := CompatAll.get m h.2 (by simpa using hρ) (by simpa using hS)
    show Compat _ _ _ _ _ _ _ _ (W.getD (m.idx + 1) false); rw [← tail_getD]; exact this
  | _ :: _, [], _, _, _, _, hρ, _ => by simp at hρ
  | _ :: _, _ :: _, [], _, _, _, _, hS => by simp at hS

theorem Lay.length : ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool},
    Lay bp n varTypes locs S W → locs.length = varTypes.length ∧ S.length = varTypes.length
  | [], [], [], _, _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, _, hl => by
    have := Lay.length hl.2.2; simp [this.1, this.2]
  | [], _ :: _, _, _, hl => hl.elim
  | [], [], _ :: _, _, hl => hl.elim
  | _ :: _, [], _, _, hl => hl.elim
  | _ :: _, _ :: _, [], _, hl => hl.elim

/-- The facts about variable `m`. -/
theorem Lay.var : ∀ {t : Ty} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}
    (m : Mem t varTypes), Lay bp n varTypes locs S W →
    Single bp n t (locs.getD m.idx default) (S.getD m.idx default) (W.getD m.idx false)
  | _, _ :: _, _ :: _, _ :: _, W, .here, hl => by
    show Single _ _ _ _ _ (W.getD 0 false); rw [← headD_eq_getD]; exact hl.1
  | _, _ :: _, _ :: _, _ :: _, W, .there m, hl => by
    have := Lay.var m hl.2.2
    show Single _ _ _ _ _ (W.getD (m.idx + 1) false); rw [← tail_getD]; exact this
  | _, _ :: _, [], _, _, _, hl => hl.elim
  | _, _ :: _, _ :: _, [], _, _, hl => hl.elim

/-- The facts about two distinct variables. -/
theorem Lay.pair : ∀ {t t' : Ty} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}
    (m : Mem t varTypes) (m' : Mem t' varTypes), m.idx ≠ m'.idx → Lay bp n varTypes locs S W →
    Compat bp t (locs.getD m.idx default) (S.getD m.idx default) (W.getD m.idx false)
      t' (locs.getD m'.idx default) (S.getD m'.idx default) (W.getD m'.idx false)
  | _, _, _ :: _, _ :: _, _ :: _, W, .here, .here, hne, _ => absurd rfl hne
  | _, _, _ :: _, _ :: _, _ :: _, W, .here, .there m', _, hl => by
    have hlen := Lay.length hl.2.2
    have := CompatAll.get m' hl.2.1 hlen.1 hlen.2
    show Compat _ _ _ _ (W.getD 0 false) _ _ _ (W.getD (m'.idx + 1) false)
    rw [← headD_eq_getD, ← tail_getD]; exact this
  | _, _, _ :: _, _ :: _, _ :: _, W, .there m, .here, _, hl => by
    have hlen := Lay.length hl.2.2
    have := (CompatAll.get m hl.2.1 hlen.1 hlen.2).symm
    show Compat _ _ _ _ (W.getD (m.idx + 1) false) _ _ _ (W.getD 0 false)
    rw [← headD_eq_getD, ← tail_getD]; exact this
  | _, _, _ :: _, _ :: _, _ :: _, W, .there m, .there m', hne, hl => by
    have := Lay.pair m m' (fun e => hne (by simp [Mem.idx, e])) hl.2.2
    show Compat _ _ _ _ (W.getD (m.idx + 1) false) _ _ _ (W.getD (m'.idx + 1) false)
    rw [← tail_getD, ← tail_getD]; exact this
  | _, _, _ :: _, [], _, _, _, _, _, hl => hl.elim
  | _, _, _ :: _, _ :: _, [], _, _, _, _, hl => hl.elim

/-- A variable without an extent has no second piece, since only a pair reference has one and a
pair reference has an extent. -/
theorem Single.snd_none {t : Ty} {l : Loc} {s : SI} {w : Bool} (h : Single bp n t l s w)
    (he : s.ext = none) : s.snd = none := by
  obtain ⟨_, h2, _⟩ := h
  cases l with
  | own o => exact h2.2.2
  | slot o _ _ => exact h2.2.2
  | ref o | aref o _ => exact h2.1
  | ref2 o =>
    obtain ⟨_, _, _, _, he', _⟩ := h2.1
    rw [he] at he'; cases he'

/-- A variable with an extent or a second piece, that is a view or a pair reference, is in memory.
-/
theorem Single.ns_of_ext {t : Ty} {l : Loc} {s : SI} {w : Bool} (h : Single bp n t l s w)
    (he : s.ext ≠ none ∨ s.snd ≠ none) : l.isSlot = false := by
  obtain ⟨_, h2, _⟩ := h
  cases l with
  | slot o k _ =>
    exfalso; rcases he with he | he
    · exact he h2.2.1
    · exact he h2.2.2
  | _ => rfl

/-- A variable without a second piece is not at a two-address location. -/
theorem Single.not_ref2 {t : Ty} {l : Loc} {s : SI} {w : Bool} (h : Single bp n t l s w)
    (hs : s.snd = none) (o : Nat) : l ≠ .ref2 o := by
  rintro rfl
  obtain ⟨_, _, _, h2, _⟩ := h.2.1.1
  rw [hs] at h2; cases h2

/-- A variable whose type is not a pair has no second piece. -/
theorem Single.snd_none_of_ty {t : Ty} {l : Loc} {s : SI} {w : Bool} (h : Single bp n t l s w)
    (ht : ∀ fs, t.data.shape ≠ .prod fs) : s.snd = none := by
  obtain ⟨_, h2, _⟩ := h
  cases l with
  | own o => exact h2.2.2
  | slot o _ _ => exact h2.2.2
  | ref o | aref o _ => exact h2.1
  | ref2 o =>
    obtain ⟨_, _, hsh, _⟩ := h2.1
    exact absurd hsh (ht _)

/-- A variable whose type is neither a `Slots`, the type of a view, nor a pair has no extent. -/
theorem VarRel.ext_none {h : Heap} {t : Ty} {v : t.carrier} {s : SI} (hv : VarRel h t v s)
    (hsnd : s.snd = none) (ht : ∀ cnt sh, t.data.shape ≠ .slots cnt sh) : s.ext = none := by
  obtain ⟨_, _, _, hx⟩ := hv
  cases he : s.ext with
  | none => rfl
  | some e =>
    obtain ⟨cnt, _, sh, hs, _⟩ := hx e he hsnd
    exact absurd hs (ht cnt sh)

/-- A variable's run-time knowledge is well formed for its type. -/
theorem Single.ok {t : Ty} {l : Loc} {s : SI} {w : Bool} (h : Single bp n t l s w) : s.Ok t := by
  obtain ⟨_, h2, _⟩ := h
  cases l with
  | own o => exact Or.inl h2.2.2
  | slot o _ _ => exact Or.inl h2.2.2
  | ref o | aref o _ => exact Or.inl h2.1
  | ref2 o => exact Or.inr h2.1

/-- A variable's storage is away from its own pointer slot. -/
theorem Single.ptrOut {t : Ty} {l : Loc} {s : SI} {w : Bool} (h : Single bp n t l s w) :
    ∀ o w', l.ptr = some (o, w') → s.Out t (bp + o) w' := by
  intro o w' e
  obtain ⟨_, h2, _⟩ := h
  cases l with
  | own o => cases e
  | slot o _ _ => cases e
  | aref _ _ => cases e
  | ref o' =>
    simp only [Loc.ptr, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    rw [SI.Out_none h2.1]; exact h2.2
  | ref2 o' =>
    simp only [Loc.ptr, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact h2.2

theorem Single.slotLe {t : Ty} {l : Loc} {s : SI} {w : Bool} (h : Single bp n t l s w) :
    l.off + l.size t ≤ n := h.1

theorem Single.mono {t : Ty} {l : Loc} {s : SI} {w : Bool} {m : Nat} (h : Single bp n t l s w)
    (hm : n ≤ m) : Single bp m t l s w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by omega, h2, h3, h4⟩

theorem Single.noW {t : Ty} {l : Loc} {s : SI} {w : Bool} (h : Single bp n t l s w) :
    Single bp n t l s false :=
  ⟨h.1, h.2.1, (fun e => by cases e), h.2.2.2⟩

theorem Compat.noW {t t' : Ty} {l l' : Loc} {s s' : SI} {w w' : Bool}
    (h : Compat bp t l s w t' l' s' w') : Compat bp t l s false t' l' s' false :=
  ⟨h.1, h.2.1, h.2.2.1, (fun e => by cases e), (fun e => by cases e)⟩

theorem CompatAll.mono_noW {t : Ty} {l : Loc} {s : SI} {w : Bool} :
    ∀ {ts : List Ty} {locs : List Loc} {S : List SI} {W : List Bool},
    CompatAll bp t l s w ts locs S W → CompatAll bp t l s false ts locs S (noW W)
  | _ :: _, _ :: _, _ :: _, W, h => by
    refine ⟨by rw [noW_headD]; exact h.1.noW, ?_⟩
    rw [noW_tail]; exact CompatAll.mono_noW h.2
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _ => trivial

/-- Fewer writable variables keep the layout. -/
theorem Lay.noW : ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool},
    Lay bp n varTypes locs S W → Lay bp n varTypes locs S (noW W)
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, W, hl => by
    refine ⟨by rw [noW_headD]; exact hl.1.noW, by rw [noW_headD, noW_tail]; exact hl.2.1.mono_noW,
      by rw [noW_tail]; exact Lay.noW hl.2.2⟩
  | [], _ :: _, _, _, hl => hl.elim
  | [], [], _ :: _, _, hl => hl.elim
  | _ :: _, [], _, _, hl => hl.elim
  | _ :: _, _ :: _, [], _, hl => hl.elim

theorem CompatAll.congrW {t : Ty} {l : Loc} {s : SI} {w : Bool} :
    ∀ {ts : List Ty} {locs : List Loc} {S : List SI} {W W' : List Bool},
    (∀ i, W.getD i false = W'.getD i false) →
    CompatAll bp t l s w ts locs S W → CompatAll bp t l s w ts locs S W'
  | _ :: _, _ :: _, _ :: _, W, W', hW, h => by
    refine ⟨by rw [headD_eq_getD, ← hW 0, ← headD_eq_getD]; exact h.1, ?_⟩
    exact CompatAll.congrW (fun i => by rw [tail_getD, tail_getD, hW]) h.2
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _, _, _ => trivial

theorem Lay.mono {m : Nat} : ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool},
    Lay bp n varTypes locs S W → n ≤ m → Lay bp m varTypes locs S W
  | [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _, hl, hm => ⟨hl.1.mono hm, hl.2.1, Lay.mono hl.2.2 hm⟩
  | [], _ :: _, _, _, hl, _ => hl.elim
  | [], [], _ :: _, _, hl, _ => hl.elim
  | _ :: _, [], _, _, hl, _ => hl.elim
  | _ :: _, _ :: _, [], _, hl, _ => hl.elim

/-- A range of the running block's free part is away from every slot and every value: slots lie
below the watermark, and live storage outside the free part. -/
theorem Lay.away {o sz : Nat} {bl : Blocks} (hb : bl.cur.base.toNat = bp) (ho : n ≤ o)
    (hc : o + sz ≤ bl.cur.size) :
    ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool},
    Lay bp n varTypes locs S W → LiveS bl (bp + n) varTypes S → Away bp o sz varTypes locs S
  | [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _, hl, hv => by
    have h1 := hl.1.slotLe
    exact ⟨Or.inr (by omega), hv.1.out (by omega) (by omega), Lay.away hb ho hc hl.2.2 hv.2⟩
  | [], _ :: _, _, _, hl, _ => hl.elim
  | [], [], _ :: _, _, hl, _ => hl.elim
  | _ :: _, [], _, _, hl, _ => hl.elim
  | _ :: _, _ :: _, [], _, hl, _ => hl.elim

theorem Away.sub {o sz o' sz' : Nat} : ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI},
    Away bp o sz varTypes locs S → o ≤ o' → o' + sz' ≤ o + sz → Away bp o' sz' varTypes locs S
  | _ :: _, _ :: _, _ :: _, ha, h1, h2 =>
    ⟨by rcases ha.1 with e | e <;> unfold Disj <;> omega,
     ha.2.1.sub (by omega) (by omega), Away.sub ha.2.2 h1 h2⟩
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _, _ => trivial

/-- A destination away from all variables is away from variable `m`. -/
theorem Away.var {o sz : Nat} : ∀ {t : Ty} {varTypes : List Ty} {locs : List Loc} {S : List SI}
    (m : Mem t varTypes), Away bp o sz varTypes locs S → locs.length = varTypes.length → S.length = varTypes.length →
    Disj o sz (locs.getD m.idx default).off ((locs.getD m.idx default).size t) ∧
      (S.getD m.idx default).Out t (bp + o) sz
  | _, _ :: _, _ :: _, _ :: _, .here, ha, _, _ => ⟨ha.1, ha.2.1⟩
  | _, _ :: _, _ :: _, _ :: _, .there m, ha, hρ, hS => by
    simpa [Mem.idx] using Away.var m ha.2.2 (by simpa using hρ) (by simpa using hS)
  | _, _ :: _, [], _, _, _, hρ, _ => by simp at hρ
  | _, _ :: _, _ :: _, [], _, _, _, hS => by simp at hS

/-- A fresh variable at an offset `o` away from every variable: owned, or slot-resident with its
reserved bytes at `o`. -/
theorem Lay.pushAtL (s : Ty) (b : Bool) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {o m : Nat} {l : Loc} (hlo : l = .own o ∨ ∃ K w, l = .slot o K w)
    (hl : Lay bp n varTypes locs S W) (ha : Away bp o s.size varTypes locs S)
    (ho : o + s.size ≤ m) (hn : n ≤ m) :
    Lay bp m (s :: varTypes) (l :: locs) (⟨bp + o, none, none, none⟩ :: S) (b :: W) := by
  have hoff : l.off = o ∧ l.size s = s.size ∧ l.ptr = none := by
    rcases hlo with rfl | ⟨K, w, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨by rw [hoff.1, hoff.2.1]; omega, by rcases hlo with rfl | ⟨K, w, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩,
    fun _ => rfl, fun H h => by cases h⟩, ?_, hl.mono hn⟩
  show CompatAll bp s l ⟨bp + o, none, none, none⟩ b varTypes locs S W
  induction varTypes generalizing locs S W with
  | nil => trivial
  | cons t ts ih =>
    cases locs with
    | nil => trivial
    | cons l' locs =>
      cases S with
      | nil => trivial
      | cons s' S =>
        obtain ⟨ha1, ha2, ha3⟩ := ha
        refine ⟨⟨.inl (by rw [hoff.1, hoff.2.1]; exact ha1), (fun o' w e => by rw [hoff.2.2] at e; cases e),
          (fun o' w e => ?_), (fun _ x hx hx' => ?_), (fun _ x hx hx' => ?_)⟩, ih hl.2.2 ha3⟩
        · obtain ⟨e1, e2⟩ := Loc.ptr_size e t
          rw [e1, e2] at ha1
          show Disj (bp + o') w (bp + o) ((SI.mk (bp + o) none none none).sz s)
          rw [SI.sz_mk_none]; unfold Disj at ha1 ⊢; omega
        · exfalso; rw [SI.In_mk, SI.sz_mk_none] at hx; exact ha2.not_In hx hx'
        · exfalso; rw [SI.In_mk, SI.sz_mk_none] at hx'; exact ha2.not_In hx' hx

/-- A fresh owned variable at an offset `o` away from every variable. -/
theorem Lay.pushAt (s : Ty) (b : Bool) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {o m : Nat} (hl : Lay bp n varTypes locs S W) (ha : Away bp o s.size varTypes locs S)
    (ho : o + s.size ≤ m) (hn : n ≤ m) :
    Lay bp m (s :: varTypes) (.own o :: locs) (⟨bp + o, none, none, none⟩ :: S) (b :: W) :=
  Lay.pushAtL s b (Or.inl rfl) hl ha ho hn

/-- A fresh owned variable at the watermark, inside the running block. -/
theorem Lay.push (s : Ty) (b : Bool) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {bl : Blocks} (hl : Lay bp n varTypes locs S W)
    (hv : LiveS bl (bp + n) varTypes S) (hb : bl.cur.base.toNat = bp)
    (hc : n + s.size ≤ bl.cur.size) :
    Lay bp (n + s.size) (s :: varTypes) (.own n :: locs) (⟨bp + n, none, none, none⟩ :: S) (b :: W) :=
  Lay.pushAt s b hl (Lay.away hb (Nat.le_refl _) hc hl hv) (Nat.le_refl _) (by omega)

/-- A fresh slot-resident variable with its reserved bytes at the watermark, inside the running
block. -/
theorem Lay.pushSlot (s : Ty) (b : Bool) (K w : Nat) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {bl : Blocks} (hl : Lay bp n varTypes locs S W)
    (hv : LiveS bl (bp + n) varTypes S) (hb : bl.cur.base.toNat = bp)
    (hc : n + s.size ≤ bl.cur.size) :
    Lay bp (n + s.size) (s :: varTypes) (.slot n K w :: locs) (⟨bp + n, none, none, none⟩ :: S) (b :: W) :=
  Lay.pushAtL s b (Or.inr ⟨K, w, rfl⟩) hl (Lay.away hb (Nat.le_refl _) hc hl hv) (Nat.le_refl _)
    (by omega)

/-- A destination below the watermark is away from a fresh variable at the watermark, owned or
slot-resident. -/
theorem Away.pushL {o sz : Nat} (s : Ty) {varTypes : List Ty} {locs : List Loc} {S : List SI} {l : Loc}
    (hl : l.off = n ∧ l.size s = s.size)
    (ha : Away bp o sz varTypes locs S) (ho : o + sz ≤ n) :
    Away bp o sz (s :: varTypes) (l :: locs) (⟨bp + n, none, none, none⟩ :: S) :=
  ⟨by rw [hl.1, hl.2]; exact Or.inl ho, Or.inl (by show bp + o + sz ≤ bp + n; omega), ha⟩

theorem Away.push {o sz : Nat} (s : Ty) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    (ha : Away bp o sz varTypes locs S) (ho : o + sz ≤ n) :
    Away bp o sz (s :: varTypes) (.own n :: locs) (⟨bp + n, none, none, none⟩ :: S) :=
  Away.pushL s ⟨rfl, rfl⟩ ha ho

end Layout

theorem _root_.Millipede.Mem.idx_lt {t : Ty} : {varTypes : List Ty} → (m : Mem t varTypes) → m.idx < varTypes.length
  | _ :: _, .here => by simp [Mem.idx]
  | _ :: _, .there m => by simp only [Mem.idx, List.length_cons]; have := m.idx_lt; omega

/-- The storage of variable `m` is live. -/
theorem LiveS.var' {bl : Blocks} {free bp n : Nat} {varTypes : List Ty} {locs : List Loc}
    {S : List SI} {W : List Bool} (hab : LiveS bl free varTypes S) (hl : Lay bp n varTypes locs S W)
    {s : Ty} (m : Mem s varTypes) : (S.getD m.idx default).Live bl free s :=
  hab.var m (by rw [hl.length.2]; exact Nat.le_refl _)

/-! ## Representation lemmas -/

/-- Without a hole, an extent or a second piece, a variable's value is represented by its bytes. -/
theorem VarRel.exact {h : Heap} {t : Ty} {v : t.carrier} {s : SI} (hv : VarRel h t v s)
    (hs : s.hole = none) (he : s.ext = none := by rfl) (hsn : s.snd = none := by rfl) :
    Data.reprBytes v (rd h s.A t.size) := by
  obtain ⟨B, hB, hm, _⟩ := hv
  rw [rd_of_getD (Data.reprBytes_length hB) fun i hi => by
    have := hm i (by rw [SI.sz_none he]; exact hi) (by simp [SI.inHole, hs])
    rwa [SI.at_none hsn] at this]
  exact hB

theorem VarRel.of_exact {h : Heap} {t : Ty} {v : t.carrier} {s : SI}
    (hv : Data.reprBytes v (rd h s.A t.size)) (he : s.ext = none := by rfl)
    (hsn : s.snd = none := by rfl) : VarRel h t v s :=
  ⟨_, hv, fun i hi _ => by
    rw [SI.at_none hsn]; exact (rd_getD h s.A t.size i (by have := s.sz_le t; omega)).symm,
    fun e h' => by rw [he] at h'; cases h'⟩

theorem VarRel.congr {h h' : Heap} {t : Ty} {v : t.carrier} {s : SI} (hv : VarRel h t v s)
    (hm : ∀ x, s.In t x → ¬ s.inHole x → h' (UInt64.ofNat x) = h (UInt64.ofNat x)) :
    VarRel h' t v s := by
  obtain ⟨B, hB, hb, hx⟩ := hv
  exact ⟨B, hB, fun i hi hn => (hm _ (SI.In_at hi) hn).trans (hb i hi hn), hx⟩

theorem PtrOk.congr {h h' : Heap} {bp : Nat} {l : Loc} {s : SI} (hp : PtrOk h bp l s)
    (hm : ∀ o w, l.ptr = some (o, w) → ∀ x, InR (bp + o) w x →
      h' (UInt64.ofNat x) = h (UInt64.ofNat x)) :
    PtrOk h' bp l s := by
  cases l with
  | own o => trivial
  | slot o _ _ => trivial
  | aref _ _ => trivial
  | ref o =>
    show decodeLE (rd h' (bp + o) 8) = _
    rw [rd_congr fun i hi => hm o 8 rfl _ ⟨by omega, by omega⟩]; exact hp
  | ref2 o =>
    refine ⟨?_, fun f A2 e => ?_⟩
    · show decodeLE (rd h' (bp + o) 8) = _
      rw [rd_congr fun i hi => hm o 16 rfl _ ⟨by omega, by omega⟩]; exact hp.1
    · rw [rd_congr fun i hi => hm o 16 rfl _ ⟨by omega, by omega⟩]; exact hp.2 f A2 e

/-- `x` is in some variable's visible storage or in some pointer slot. -/
def Vis (bp : Nat) : List Ty → List Loc → List SI → Nat → Prop
  | t :: ts, l :: locs, s :: S, x =>
    (s.In t x ∧ ¬ s.inHole x) ∨ (∃ o w, l.ptr = some (o, w) ∧ InR (bp + o) w x) ∨
      Vis bp ts locs S x
  | _, _, _, _ => False

/-- The representation of the environment only depends on the visible bytes. -/
theorem MEnvRel.congr {h h' : Heap} {bp : Nat} : ∀ {varTypes : List Ty} {env : Env varTypes} {locs : List Loc}
    {S : List SI}, MEnvRel h bp env locs S →
    (∀ x, Vis bp varTypes locs S x → h' (UInt64.ofNat x) = h (UInt64.ofNat x)) → MEnvRel h' bp env locs S
  | _, .nil, _, _, _, _ => trivial
  | _, .cons _ _, _l :: _ρ, _s :: _S, hr, hm =>
    ⟨fun hs => (hr.1 hs).congr fun x h1 h2 => hm x (Or.inl ⟨h1, h2⟩),
     hr.2.1.congr fun o w e x hx => hm x (Or.inr (Or.inl ⟨o, w, e, hx⟩)),
     MEnvRel.congr hr.2.2 fun x hx => hm x (Or.inr (Or.inr hx))⟩
  | _, .cons _ _, [], _, hr, _ => hr.elim
  | _, .cons _ _, _ :: _, [], hr, _ => hr.elim

/-- A byte of a variable's live storage lies in a live block, and below the watermark `free` or at
or above the running block's end. -/
theorem SI.Live.in {bl : Blocks} {free : Nat} {t : Ty} {s : SI} {x : Nat} (h : s.Live bl free t)
    (hx : s.In t x) : InLive bl x ∧ (x < free ∨ bl.cur.base.toNat + bl.cur.size ≤ x) := by
  refine ⟨?_, ?_⟩
  · -- the byte is in one of the storage's covered pieces
    obtain ⟨k, hk, rfl⟩ := hx
    have h1 := h.1
    unfold InLive SI.at
    split at h1
    · exact h1.mono (by omega) (by omega)
    · split
      · exact h1.1.mono (by omega) (by omega)
      · exact h1.2.mono (by omega) (by omega)
  · -- the storage is away from the free part `[free, end)`
    by_cases h1 : x < free
    · exact Or.inl h1
    by_cases h2 : bl.cur.base.toNat + bl.cur.size ≤ x
    · exact Or.inr h2
    exact absurd hx (h.2.not_In ⟨by omega, by omega⟩)

/-- A visible byte of a frame laid out at the running block's base lies in a live block, and below
the watermark or at or above the running block's end. A pointer slot is below the watermark, and
a variable's storage is live by `LiveS`. -/
theorem Lay.vis_live {bl : Blocks} {bp n : Nat} (hb : bl.cur.base.toNat = bp) (hn : n ≤ bl.cur.size) :
    ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}
    {x : Nat}, Lay bp n varTypes locs S W → LiveS bl (bp + n) varTypes S → Vis bp varTypes locs S x →
      InLive bl x ∧ (x < bp + n ∨ bp + bl.cur.size ≤ x)
  | t :: _, _ :: _, _ :: _, _, x, hl, hL, hv => by
    rcases hv with ⟨h1, _⟩ | ⟨o, w, e, h1⟩ | hv
    · have := hL.1.in h1; rw [hb] at this; exact this
    · have := hl.1.slotLe; obtain ⟨e1, e2⟩ := Loc.ptr_size e t
      unfold InR at h1
      exact ⟨Blocks.Covers.cur (by omega) (by omega), Or.inl (by omega)⟩
    · exact Lay.vis_live hb hn hl.2.2 hL.2 hv
  | [], _, _, _, _, _, _, hv => hv.elim
  | _ :: _, [], _, _, _, _, _, hv => hv.elim
  | _ :: _, _ :: _, [], _, _, _, _, hv => hv.elim

/-- `Lay.vis_live` for a frame layout. -/
theorem FrameLayout.vis {bl : Blocks} {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) {x : Nat}
    (hv : Vis shape.frameBase varTypes shape.locations shape.slotInfo x) :
    InLive bl x ∧ (x < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ x) :=
  Lay.vis_live layout.base layout.fits layout.lay layout.live hv

theorem Away.not_vis {bp o sz : Nat} : ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {x : Nat},
    Away bp o sz varTypes locs S → InR (bp + o) sz x → ¬ Vis bp varTypes locs S x
  | t :: _, l :: _, _ :: _, x, ha, hx, hv => by
    rcases hv with ⟨h1, _⟩ | ⟨o', w, e, h1⟩ | hv
    · exact ha.2.1.not_In hx h1
    · obtain ⟨e1, e2⟩ := Loc.ptr_size e t
      have := ha.1; rw [e1, e2] at this
      rcases this with e | e <;> unfold InR at hx h1 <;> omega
    · exact Away.not_vis ha.2.2 hx hv
  | [], _, _, _, _, _, hv => hv
  | _ :: _, [], _, _, _, _, hv => hv
  | _ :: _, _ :: _, [], _, _, _, hv => hv

/-- Writes in the running block's free part keep the environment: memory unchanged at every live
byte below the watermark or at or above the running block's end keeps the variables. -/
theorem MEnvRel.above {h h' : Heap} {bl : Blocks} {varTypes : List Ty} {shape : FrameShape}
    {env : Env varTypes} (hr : MEnvRel h shape.frameBase env shape.locations shape.slotInfo)
    (layout : FrameLayout bl varTypes shape)
    (hm : ∀ a, InLive bl a → a < shape.frameBase + shape.frameBytes ∨
      shape.frameBase + bl.cur.size ≤ a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) :
    MEnvRel h' shape.frameBase env shape.locations shape.slotInfo :=
  hr.congr fun x hx => have hv := layout.vis hx; hm x hv.1 hv.2

/-- A write away from every variable keeps the environment. -/
theorem MEnvRel.wr_away {h : Heap} {bl : Blocks} {varTypes : List Ty} {shape : FrameShape}
    {env : Env varTypes} {d : Nat} (henv : MEnvRel h shape.frameBase env shape.locations shape.slotInfo)
    (layout : FrameLayout bl varTypes shape) (B : List UInt8)
    (ha : Away shape.frameBase d B.length varTypes shape.locations shape.slotInfo)
    (hb : shape.frameBase + d + B.length ≤ UInt64.size) :
    MEnvRel (wr h (shape.frameBase + d) B) shape.frameBase env shape.locations shape.slotInfo :=
  henv.congr fun x hx => by
    have := (layout.vis hx).1.lt layout.sep
    exact wr_other h (shape.frameBase + d) B x (by simp only [UInt64.size]; omega) hb (by
      by_cases h1 : x < shape.frameBase + d
      · exact Or.inl h1
      · exact Or.inr (Nat.le_of_not_lt fun h2 => ha.not_vis ⟨by omega, by omega⟩ hx))

/-- With no writable variable, a visible address is in no writable storage. -/
theorem InW.noW : ∀ {varTypes : List Ty} {S : List SI} {W : List Bool} {x : Nat}, ¬ InW varTypes S (noW W) x
  | _ :: _, _ :: _, W, x, h => by
    rcases h with ⟨h, _⟩ | h
    · rw [noW_headD] at h; cases h
    · rw [noW_tail] at h; exact InW.noW h
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h

/-- When no variable is writable, memory unchanged on the protected addresses is unchanged on the
variables. -/
theorem MEnvRel.of_prot {h h' : Heap} {bl : Blocks} {varTypes : List Ty} {shape : FrameShape}
    {env : Env varTypes} {d sz : Nat} {W : List Bool}
    (hr : MEnvRel h shape.frameBase env shape.locations shape.slotInfo)
    (layout : FrameLayout bl varTypes shape)
    (ha : Away shape.frameBase d sz varTypes shape.locations shape.slotInfo)
    (hm : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d sz varTypes shape.slotInfo (noW W) a →
      InLive bl a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) :
    MEnvRel h' shape.frameBase env shape.locations shape.slotInfo :=
  hr.congr fun _x hx => have hv := layout.vis hx
    hm _ ⟨hv.2, fun h1 => ha.not_vis h1 hx, InW.noW⟩ hv.1

/-- What the relation says of variable `m`: the representation of its value when it is in memory,
and its reference slot. -/
theorem MEnvRel.get' {h : Heap} {bp : Nat} {t : Ty} : ∀ {varTypes : List Ty} {env : Env varTypes}
    {locs : List Loc} {S : List SI} (m : Mem t varTypes), MEnvRel h bp env locs S →
    ((locs.getD m.idx default).isSlot = false ∨ t.slotTy = false →
      VarRel h t (env.get m) (S.getD m.idx default)) ∧
      PtrOk h bp (locs.getD m.idx default) (S.getD m.idx default)
  | _, .cons _ _, _ :: _, _ :: _, .here, hr => ⟨hr.1, hr.2.1⟩
  | _, .cons _ _, _ :: _, _ :: _, .there m, hr => by
    simpa [Mem.idx] using MEnvRel.get' m hr.2.2
  | _, .cons _ _, [], _, _, hr => hr.elim
  | _, .cons _ _, _ :: _, [], _, hr => hr.elim

/-- The value of a variable in memory. -/
theorem MEnvRel.get {h : Heap} {bp : Nat} {t : Ty} {varTypes : List Ty} {env : Env varTypes}
    {locs : List Loc} {S : List SI} (m : Mem t varTypes) (hr : MEnvRel h bp env locs S)
    (hns : (locs.getD m.idx default).isSlot = false) :
    VarRel h t (env.get m) (S.getD m.idx default) ∧
      PtrOk h bp (locs.getD m.idx default) (S.getD m.idx default) :=
  ⟨(hr.get' m).1 (Or.inl hns), (hr.get' m).2⟩

/-- The value of a variable of a type that is never slot-resident. -/
theorem MEnvRel.get_ty {h : Heap} {bp : Nat} {t : Ty} {varTypes : List Ty} {env : Env varTypes}
    {locs : List Loc} {S : List SI} (m : Mem t varTypes) (hr : MEnvRel h bp env locs S)
    (ht : t.slotTy = false) :
    VarRel h t (env.get m) (S.getD m.idx default) ∧
      PtrOk h bp (locs.getD m.idx default) (S.getD m.idx default) :=
  ⟨(hr.get' m).1 (Or.inr ht), (hr.get' m).2⟩

/-- Changing a slot-resident variable's value keeps the memory relation. -/
theorem MEnvRel.set_slot {h : Heap} {bp : Nat} {t : Ty} : ∀ {varTypes : List Ty} {env : Env varTypes}
    {locs : List Loc} {S : List SI} (m : Mem t varTypes) (v : t.carrier),
    t.slotTy = true → (locs.getD m.idx default).isSlot = true → MEnvRel h bp env locs S →
    MEnvRel h bp (env.set m v) locs S
  | _, .cons _ _, _ :: _, _ :: _, .here, _, ht, hs, hr =>
    ⟨(fun h' => by simp [Mem.idx] at hs; rw [hs, ht] at h'; simp at h'), hr.2.1, hr.2.2⟩
  | _, .cons _ _, _ :: _, _ :: _, .there m, v, ht, hs, hr =>
    ⟨hr.1, hr.2.1, MEnvRel.set_slot m v ht (by simpa [Mem.idx] using hs) hr.2.2⟩
  | _, .cons _ _, [], _, _, _, _, _, hr => hr.elim
  | _, .cons _ _, _ :: _, [], _, _, _, _, hr => hr.elim

/-! ## Holes and atoms -/

/-- An atom that respects every hole's loan reads no variable with a hole. -/
theorem _root_.Millipede.Atom.noHole {varTypes : List Ty} {t : Ty} {S : List SI} (a : Atom varTypes t)
    (ha : ∀ i H, (S.getD i default).hole = some H → a.Avoids i ⟨true, H.path⟩) :
    ∀ m, a = .var m → (S.getD m.idx default).hole = none := by
  intro m e; subst e
  cases hh : (S.getD m.idx default).hole with
  | none => rfl
  | some H =>
    have := ha m.idx H hh rfl
    simp [Loan.blocks, Sel.overlap_nil_right] at this

/-- `HoleAv` passes to a subterm in the same context. -/
theorem HoleAv.sub {varTypes : List Ty} {t u : Ty} {e : Exp [] varTypes t} {e' : Exp [] varTypes u} {S : List SI}
    (h : HoleAv e S) (he : ∀ i l, e.Avoids i l → e'.Avoids i l) : HoleAv e' S :=
  fun i H hH => he _ _ (h i H hH)

/-- `HoleAv` passes to a subterm under a binder without a hole. -/
theorem HoleAv.push {varTypes : List Ty} {t u s : Ty} {e : Exp [] varTypes t} {e' : Exp [] (s :: varTypes) u} {S : List SI}
    (si : SI) (hsi : si.hole = none) (h : HoleAv e S)
    (he : ∀ i l, e.Avoids i l → e'.Avoids (i + 1) l) : HoleAv e' (si :: S) := by
  intro i H hH
  cases i with
  | zero => simp [hsi] at hH
  | succ i => exact he _ _ (h i H (by simpa using hH))

/-- `HoleAv` passes to a subterm under two binders without a hole. -/
theorem HoleAv.push2 {varTypes : List Ty} {t u s₁ s₂ : Ty} {e : Exp [] varTypes t} {e' : Exp [] (s₁ :: s₂ :: varTypes) u}
    {S : List SI} (si sj : SI) (hsi : si.hole = none) (hsj : sj.hole = none) (h : HoleAv e S)
    (he : ∀ i l, e.Avoids i l → e'.Avoids (i + 2) l) : HoleAv e' (si :: sj :: S) := by
  intro i H hH
  match i, hH with
  | 0, hH => simp [hsi] at hH
  | 1, hH => simp [hsj] at hH
  | i + 2, hH => exact he _ _ (h i H (by simpa using hH))

/-! ## Slot-resident variables

The frame relation `FEnvRel` says that the slots of each slot-resident variable hold the words of
its value. The slots are numbered from `FR` in binding order, so distinct variables have disjoint
slots and a new binder's slots are none of the old ones. Scratch code keeps every slot from `FR` on,
and a subterm keeps the slots of the variables it may not write. -/

section Slots

/-! ### Words of chunks -/

theorem WordsAt.congr {f f' : Frame} : ∀ {k : Nat} {B : List UInt8} {n : Nat},
    WordsAt f k B n → (∀ x, k ≤ x → x < k + n → f' x = f x) → WordsAt f' k B n
  | _, _, 0, _, _ => trivial
  | k, _, n + 1, h, hm => ⟨by rw [hm k (Nat.le_refl _) (by omega)]; exact h.1,
      WordsAt.congr h.2 fun x h1 h2 => hm x (by omega) (by omega)⟩

theorem WordsRel.congr {f f' : Frame} {t : Ty} {v : t.carrier} {k : Nat} (h : WordsRel t v f k)
    (hm : ∀ x, k ≤ x → x < k + t.slotN → f' x = f x) : WordsRel t v f' k :=
  let ⟨B, hB, hw⟩ := h; ⟨B, hB, hw.congr hm⟩

/-! ### The frame relation -/

theorem FEnvRel.get {f : Frame} {t : Ty} : ∀ {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S : List SI}
    (m : Mem t varTypes), FEnvRel f env locs S → ∀ {k : Nat}, (locs.getD m.idx default).slot? = some k →
    t.slotTy = true ∧ (locs.getD m.idx default).nw = t.slotN ∧ WordsRel t (env.get m) f k
  | _, .cons _ _, l :: _, _, .here, hr, k, hk => by
    cases l with
    | slot o k' n =>
      simp only [Mem.idx, List.getD_cons_zero, Loc.slot?_slot, Option.some.injEq] at hk
      subst hk; exact ⟨hr.1.2.1, hr.1.2.2.1, hr.1.2.2.2⟩
    | _ => simp [Mem.idx] at hk
  | _, .cons _ _, _ :: _, _, .there m, hr, _, hk => FEnvRel.get m hr.2 (by simpa [Mem.idx] using hk)
  | _, .cons _ _, [], _, _, hr, _, _ => hr.elim

theorem FEnvRel.congr {f f' : Frame} : ∀ {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S : List SI},
    FEnvRel f env locs S → (∀ i x, (locs.getD i default).holds x = true → f' x = f x) →
    FEnvRel f' env locs S
  | _, .nil, _, _, hr, _ => hr
  | _, .cons _ _, l :: _, _, hr, hm => by
    refine ⟨?_, FEnvRel.congr hr.2 fun i x hx => hm (i + 1) x (by simpa using hx)⟩
    have h1 := hr.1
    cases l with
    | slot o k n =>
      obtain ⟨h1, h2, h3, hw⟩ := h1
      exact ⟨h1, h2, h3, hw.congr fun x hx1 hx2 => hm 0 x (by simp; omega)⟩
    | aref o k => exact ⟨h1.1, by rw [hm 0 k (by simp)]; exact h1.2⟩
    | _ => trivial
  | _, .cons _ _, [], _, hr, _ => hr.elim

/-- A context without slot-resident variables: any frame represents them. -/
theorem FEnvRel.of_none {f : Frame} : ∀ {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S : List SI},
    locs.length = varTypes.length → (∀ i, (locs.getD i default).base? = none) → FEnvRel f env locs S
  | _, .nil, _, _, hl, _ => List.eq_nil_of_length_eq_zero hl
  | _, .cons _ _, l :: _, _, hl, hn => by
    refine ⟨?_, FEnvRel.of_none (by simpa using hl) fun i => by simpa using hn (i + 1)⟩
    have := hn 0
    cases l <;> simp_all [SlotRel]
  | _, .cons _ _, [], _, hl, _ => by simp at hl

theorem SlotsOk.holds {locs : List Loc} (h : SlotsOk locs) (i x : Nat)
    (hx : (locs.getD i default).holds x = true) : FR ≤ x ∧ x < FR + slotsIn locs := by
  obtain ⟨k, hk, h1, h2⟩ := Loc.holds_iff.1 hx
  have := h.range i k hk; omega

/-- Distinct variables hold distinct slots. -/
theorem SlotsOk.inj : ∀ {locs : List Loc}, SlotsOk locs → ∀ {i j x : Nat},
    (locs.getD i default).holds x = true → (locs.getD j default).holds x = true → i = j
  | [], _, i, _, _, hi, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, h, 0, j + 1, x, hi, hj => by
    obtain ⟨k, hk, h1, _⟩ := Loc.holds_iff.1 hi
    have e := h.1 k (by simpa using hk)
    have := h.2.holds j x (by simpa using hj); omega
  | _ :: _, h, i + 1, 0, x, hi, hj => by
    obtain ⟨k, hk, h1, _⟩ := Loc.holds_iff.1 hj
    have e := h.1 k (by simpa using hk)
    have := h.2.holds i x (by simpa using hi); omega
  | _ :: locs, h, i + 1, j + 1, x, hi, hj => by
    rw [SlotsOk.inj h.2 (i := i) (j := j) (x := x) (by simpa using hi) (by simpa using hj)]

/-- The slots `FR … FR + slotsIn locs - 1` are all held by variables. -/
theorem SlotsOk.cover : ∀ {locs : List Loc}, SlotsOk locs → ∀ x, FR ≤ x → x < FR + slotsIn locs →
    ∃ i, (locs.getD i default).holds x = true
  | [], _, _, h1, hx => by simp only [slotsIn, Nat.add_zero] at hx; omega
  | l :: locs, h, x, h1, h2 => by
    by_cases hx : x < FR + slotsIn locs
    · obtain ⟨i, hi⟩ := SlotsOk.cover h.2 x h1 hx
      exact ⟨i + 1, by simpa using hi⟩
    · refine ⟨0, ?_⟩
      simp only [slotsIn_cons] at h2
      cases l with
      | slot o k n =>
        have e := h.1 k rfl
        simp only [List.getD_cons_zero, Loc.holds_slot, Loc.nw_slot] at h2 ⊢
        simp; omega
      | aref o k => have e := h.1 k rfl; simp at h2 ⊢; omega
      | _ => simp at h2; omega

/-- A variable's slots from `k` start at or above another's first slot `x`, or lie wholly below it.
-/
theorem SlotsOk.ov {locs : List Loc} (hok : SlotsOk locs) {i j x k : Nat}
    (hi : (locs.getD i default).slot? = some x) (hni : 1 ≤ (locs.getD i default).nw)
    (hj : (locs.getD j default).slot? = some k) : x ≤ k ∨ k + (locs.getD j default).nw ≤ x := by
  refine Classical.byContradiction fun hc => ?_
  have e := hok.inj (i := i) (j := j) (x := x)
    (Loc.holds_iff.2 ⟨x, Loc.base?_of_slot? hi, Nat.le_refl _, by omega⟩)
    (Loc.holds_iff.2 ⟨k, Loc.base?_of_slot? hj, by omega, by omega⟩)
  subst e; rw [hi] at hj; cases hj; omega

/-- Slot-resident variables' slots are from `FR` on. -/
theorem FEnvRel.ge {f : Frame} : ∀ {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S : List SI}, FEnvRel f env locs S →
    ∀ i x, (locs.getD i default).holds x = true → FR ≤ x
  | _, .nil, [], _, _, i, x, hx => by simp at hx
  | _, .nil, _ :: _, _, hr, _, _, _ => by cases hr
  | _, .cons _ _, l :: _, _, hr, 0, x, hx => by
    cases l with
    | slot o k n => simp at hx; exact Nat.le_trans hr.1.1 hx.1
    | aref o k => simp at hx; exact hx ▸ hr.1.1
    | _ => simp at hx
  | _, .cons _ _, _ :: _, _, hr, i + 1, x, hx => FEnvRel.ge hr.2 i x (by simpa using hx)
  | _, .cons _ _, [], _, hr, _, _, _ => hr.elim

/-- The frame slot of a variable at `aref` holds its referent's address. -/
theorem FEnvRel.aref_addr {f : Frame} : ∀ {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S : List SI}
    {i o k : Nat}, FEnvRel f env locs S → locs.getD i default = .aref o k →
    FR ≤ k ∧ f k = UInt64.ofNat (S.getD i default).A
  | _, .nil, [], _, _, _, _, _, hk => by simp at hk
  | _, .nil, _ :: _, _, _, _, _, hr, _ => by cases hr
  | _, .cons _ _, l :: _, S, 0, _, _, hr, hk => by
    simp only [List.getD_cons_zero] at hk; subst hk
    cases S <;> exact hr.1
  | _, .cons _ _, _ :: _, S, i + 1, _, _, hr, hk => by
    have := FEnvRel.aref_addr hr.2 (by simpa using hk)
    cases S <;> simpa using this
  | _, .cons _ _, [], _, _, _, _, hr, _ => hr.elim

/-- The frame represents the slot-resident variables after scratch code, which keeps every slot
from `FR` on. -/
theorem FEnvRel.keep {f f' : Frame} {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S : List SI}
    (hr : FEnvRel f env locs S) (hk : ∀ x, FR ≤ x → f' x = f x) : FEnvRel f' env locs S :=
  hr.congr fun i x h => hk x (hr.ge i x h)

/-- The frame relation depends only on the slot-resident variables' values. -/
theorem FEnvRel.env_congr {f : Frame} : ∀ {varTypes : List Ty} {env env' : Env varTypes} {locs : List Loc} {S : List SI},
    FEnvRel f env locs S → (∀ {s : Ty} (m : Mem s varTypes), (locs.getD m.idx default).isSlot = true →
      env'.get m = env.get m) → FEnvRel f env' locs S
  | _, .nil, .nil, _, _, hr, _ => hr
  | _, .cons v env, .cons v' env', l :: locs, _, hr, h => by
    refine ⟨?_, FEnvRel.env_congr hr.2 fun m hm => h (.there m) (by simpa [Mem.idx] using hm)⟩
    have h1 := hr.1
    cases l with
    | slot o k n =>
      have e : v' = v := h .here (by simp [Mem.idx])
      rw [e]; exact h1
    | _ => exact h1
  | _, .cons _ _, .cons _ _, [], _, hr, _ => hr.elim

/-- The frame relation depends on the static facts only through the addresses `A`. -/
theorem FEnvRel.si_congr {f : Frame} : ∀ {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S S' : List SI},
    FEnvRel f env locs S → (∀ i, (S'.getD i default).A = (S.getD i default).A) → FEnvRel f env locs S'
  | _, .nil, _, _, _, hr, _ => hr
  | _, .cons _ _, l :: _, S, S', hr, hA => ⟨by
      have h1 := hr.1
      cases l with
      | aref o k =>
        refine ⟨h1.1, ?_⟩; rw [h1.2]; have := hA 0; cases S <;> cases S' <;> simp_all
      | _ => exact h1,
      FEnvRel.si_congr hr.2 fun i => by cases S <;> cases S' <;> simpa using hA (i + 1)⟩
  | _, .cons _ _, [], _, _, hr, _ => hr.elim

/-- Writing a place rooted at a variable in memory keeps the frame relation. -/
theorem FEnvRel.place_set {f : Frame} {varTypes : List Ty} {t : Ty} {env : Env varTypes} {locs : List Loc} {S : List SI}
    (hr : FEnvRel f env locs S) (p : Place varTypes t) (hns : (locs.getD p.root default).isSlot = false)
    (v : t.carrier) : FEnvRel f (p.set env v) locs S :=
  hr.env_congr fun m hm => Place.get_set_ne p env v m fun e => by rw [e, hns] at hm; cases hm

/-- Writing a slot-resident variable's slots with its new value, which changes no other variable's
slot. -/
theorem FEnvRel.set_slots {f f' : Frame} {t : Ty} : ∀ {varTypes : List Ty} {env : Env varTypes}
    {locs : List Loc} {S : List SI} (m : Mem t varTypes) (v : t.carrier) {k : Nat}, SlotsOk locs →
    (locs.getD m.idx default).slot? = some k → WordsRel t v f' k →
    (∀ x, FR ≤ x → (locs.getD m.idx default).holds x = false → f' x = f x) → FEnvRel f env locs S →
    FEnvRel f' (env.set m v) locs S
  | _, .cons _ env, l :: locs, _, .here, v, k, hok, hk, hw, hout, hr => by
    cases l with
    | slot o k' n =>
      simp only [Mem.idx, List.getD_cons_zero, Loc.slot?_slot, Option.some.injEq] at hk; subst hk
      refine ⟨⟨hr.1.1, hr.1.2.1, hr.1.2.2.1, hw⟩, hr.2.congr fun i x hx =>
        hout x (hok.2.holds i x hx).1 ?_⟩
      have := hok.2.holds i x hx
      have e := hok.1 k' rfl
      simp only [Mem.idx, List.getD_cons_zero, Loc.holds_slot]; simp; omega
    | _ => simp [Mem.idx] at hk
  | _, .cons x env, l :: locs, _, .there m, v, k, hok, hk, hw, hout, hr => by
    have hk' : (locs.getD m.idx default).slot? = some k := by simpa [Mem.idx] using hk
    refine ⟨?_, FEnvRel.set_slots m v hok.2 hk' hw
      (fun y hy1 hy => hout y hy1 (by simpa [Mem.idx] using hy)) hr.2⟩
    have h1 := hr.1
    cases l with
    | slot o k' n' =>
      obtain ⟨h1, h2, h3, hw'⟩ := h1
      have e := hok.1 k' rfl
      refine ⟨h1, h2, h3, hw'.congr fun y hy1 hy2 => hout y (by omega) ?_⟩
      have := hok.2.range m.idx k (Loc.base?_of_slot? hk')
      cases hh : (locs.getD m.idx default).holds y with
      | false => simpa [Mem.idx] using hh
      | true => have := hok.2.holds m.idx y hh; subst h3; omega
    | aref o k' =>
      have e := hok.1 k' rfl
      have := hok.2.range m.idx k (Loc.base?_of_slot? hk')
      refine ⟨h1.1, ?_⟩; rw [hout k' h1.1 ?_]; exact h1.2
      cases hh : (locs.getD m.idx default).holds k' with
      | false => simpa [Mem.idx] using hh
      | true => have := hok.2.holds m.idx k' hh; omega
    | _ => trivial
  | _, .cons _ _, [], _, _, _, _, _, _, _, _, hr => hr.elim

/-- The frame relation holds after a subterm that may write none of the slot-resident variables. -/
theorem FEnvRel.prot {f f' : Frame} {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S : List SI} {W : List Bool}
    (hr : FEnvRel f env locs S)
    (hk : ∀ x, FR ≤ x → SProt locs (noW W) x → f' x = f x) : FEnvRel f' env locs S :=
  hr.congr fun i x h => hk x (hr.ge i x h) ⟨i, h, .inl (noW_getD W i)⟩

/-- The frame relation holds after code that writes only scratch slots and slots from
`FR + slotsIn locs` on, which belong to a new binder. -/
theorem FEnvRel.below {f f' : Frame} {varTypes : List Ty} {env : Env varTypes} {locs : List Loc} {S : List SI}
    (hr : FEnvRel f env locs S) (hok : SlotsOk locs)
    (hk : ∀ x, FR ≤ x → x < FR + slotsIn locs → f' x = f x) :
    FEnvRel f' env locs S :=
  hr.congr fun i x h => hk x (hok.holds i x h).1 (hok.holds i x h).2

theorem SProt.push {locs : List Loc} {W : List Bool} {x : Nat} (l : Loc) (b : Bool)
    (h : SProt locs W x) : SProt (l :: locs) (b :: W) x :=
  let ⟨i, h1, h2⟩ := h; ⟨i + 1, by simpa using h1, by simpa using h2⟩

/-- A slot of a writable variable that is not at `aref` is not protected. -/
theorem SlotsOk.sprot_ne {locs : List Loc} {W : List Bool} {i y : Nat} (hok : SlotsOk locs)
    (hp : SProt locs W y) (hm : (locs.getD i default).holds y = true) (hW : W.getD i false = true)
    (ha : (locs.getD i default).isAref = false) : False := by
  obtain ⟨j, hj, hwj⟩ := hp
  rw [hok.inj hj hm, hW, ha] at hwj; simp at hwj

/-- A protected slot belongs to a slot-resident variable, so it is below `FR + slotsIn locs`. -/
theorem SProt.lt {locs : List Loc} {W : List Bool} {x : Nat} (hok : SlotsOk locs) (h : SProt locs W x) :
    x < FR + slotsIn locs :=
  let ⟨i, h1, _⟩ := h; (hok.holds i x h1).2

theorem SlotsOk.of_none : ∀ {locs : List Loc}, (∀ i, (locs.getD i default).base? = none) → SlotsOk locs
  | [], _ => trivial
  | _ :: _, h => ⟨(fun k hk => by have := h 0; simp at this; rw [this] at hk; cases hk),
      SlotsOk.of_none fun i => by simpa using h (i + 1)⟩

/-- A context without slot-resident variables, such as a callee's parameters. -/
theorem SlotHyp.of_none {varTypes : List Ty} {t : Ty} {e : Exp [] varTypes t} {tm : Tl} {locs : List Loc} {S : List SI}
    {env : Env varTypes} {f : Frame} (hρ : locs.length = varTypes.length)
    (h : ∀ i, (locs.getD i default).base? = none) : SlotHyp e tm locs S env f :=
  ⟨SlotsOk.of_none h, FEnvRel.of_none hρ h, fun i hi => by
    obtain ⟨k, hk⟩ := Loc.isSlot_iff.1 hi; rw [Loc.slot?_of_base?_none (h i)] at hk; cases hk⟩

/-- A variable the term addresses is in memory. -/
theorem SlotHyp.ns_of_addr {varTypes : List Ty} {t : Ty} {e : Exp [] varTypes t} {tm : Tl} {locs : List Loc} {S : List SI}
    {env : Env varTypes} {f : Frame} (H : SlotHyp e tm locs S env f) {i : Nat} (h : e.noAddr i = false) :
    (locs.getD i default).isSlot = false := by
  cases hs : (locs.getD i default).isSlot
  · rfl
  · rw [(H.na i hs).1] at h; cases h

/-- A variable the tail mode hands back in place is in memory. -/
theorem SlotHyp.ns_of_tm {varTypes : List Ty} {t : Ty} {e : Exp [] varTypes t} {tm : Tl} {locs : List Loc} {S : List SI}
    {env : Env varTypes} {f : Frame} (H : SlotHyp e tm locs S env f) {i : Nat} (h : i ∈ tm.vars) :
    (locs.getD i default).isSlot = false := by
  cases hs : (locs.getD i default).isSlot
  · rfl
  · exact absurd h (H.na i hs).2

/-- The slot-resident variables' facts pass to a term in the same context. -/
theorem SlotHyp.sub {varTypes : List Ty} {t t' : Ty} {e : Exp [] varTypes t} {e' : Exp [] varTypes t'} {tm tm' : Tl}
    {locs : List Loc} {S : List SI} {env env' : Env varTypes} {f f' : Frame} (H : SlotHyp e tm locs S env f)
    {S₂ : List SI} (hrel : FEnvRel f' env' locs S₂)
    (hna : ∀ i, e.noAddr i = true → i ∉ tm.vars → e'.noAddr i = true ∧ i ∉ tm'.vars) :
    SlotHyp e' tm' locs S₂ env' f' :=
  ⟨H.ok, hrel, fun i hi => hna i (H.na i hi).1 (H.na i hi).2⟩

/-- The slot-resident variables' facts pass to a term under one more binder at location `l`. The
binder is slot-resident only in the next slots, and then not addressed by the term, and the tail
mode `tm'` hands back in place only the binder or variables that `tm` hands back. -/
theorem SlotHyp.pushT {varTypes : List Ty} {s t t' : Ty} {e : Exp [] varTypes t} {e' : Exp [] (s :: varTypes) t'} {tm : Tl}
    {locs : List Loc} {S : List SI} {env : Env varTypes} {f : Frame} (H : SlotHyp e tm locs S env f) (l : Loc)
    (hl : ∀ k, l.base? = some k → k = FR + slotsIn locs) {tm' : Tl} {v : s.carrier} {S₂ : List SI}
    {env' : Env varTypes}
    {f' : Frame} (hrel : FEnvRel f' (.cons v env') (l :: locs) S₂)
    (h0 : l.isSlot = true → e'.noAddr 0 = true ∧ 0 ∉ tm'.vars)
    (hna : ∀ i, e.noAddr i = true → e'.noAddr (i + 1) = true)
    (htm : ∀ i, i + 1 ∈ tm'.vars → i ∈ tm.vars) :
    SlotHyp e' tm' (l :: locs) S₂ (.cons v env') f' := by
  refine ⟨⟨hl, H.ok⟩, hrel, fun i hi => ?_⟩
  cases i with
  | zero => exact h0 (by simpa using hi)
  | succ i =>
    have := H.na i (by simpa using hi)
    exact ⟨hna i this.1, fun h => this.2 (htm i h)⟩

/-- `SlotHyp.pushT` in the tail mode `tm.up`. -/
theorem SlotHyp.push {varTypes : List Ty} {s t t' : Ty} {e : Exp [] varTypes t} {e' : Exp [] (s :: varTypes) t'} {tm : Tl}
    {locs : List Loc} {S : List SI} {env : Env varTypes} {f : Frame} (H : SlotHyp e tm locs S env f) (l : Loc)
    (hl : ∀ k, l.base? = some k → k = FR + slotsIn locs) {v : s.carrier} {S₂ : List SI} {env' : Env varTypes}
    {f' : Frame}
    (hrel : FEnvRel f' (.cons v env') (l :: locs) S₂) (h0 : l.isSlot = true → e'.noAddr 0 = true)
    (hna : ∀ i, e.noAddr i = true → e'.noAddr (i + 1) = true) :
    SlotHyp e' tm.up (l :: locs) S₂ (.cons v env') f' :=
  H.pushT l hl hrel (fun h => ⟨h0 h, Tl.zero_not_mem_up tm⟩) hna fun _ h => Tl.succ_mem_up.1 h

/-- A slot protected from a term is protected from a term that may write nothing. -/
theorem SProt.noW {locs : List Loc} {W W' : List Bool} {x : Nat} (h : SProt locs W x) :
    SProt locs (noW W') x :=
  let ⟨i, h1, _⟩ := h; ⟨i, h1, .inl (noW_getD W' i)⟩

/-- A slot protected from a term is protected from one that may write less. -/
theorem SProt.wle {locs : List Loc} {W W' : List Bool} {x : Nat} (h : SProt locs W x)
    (hW : ∀ i, W'.getD i false = true → W.getD i false = true) : SProt locs W' x := by
  obtain ⟨i, h1, h2 | h2⟩ := h
  · refine ⟨i, h1, .inl ?_⟩
    cases e : W'.getD i false
    · rfl
    · rw [hW i e] at h2; cases h2
  · exact ⟨i, h1, .inr h2⟩

/-- The protected slots are below a word destination. -/
theorem SProt.lt_word {locs : List Loc} {W : List Bool} {k x : Nat} (hk : (Tl.word k).Ok W locs)
    (h : SProt locs W x) : x < k := by
  obtain ⟨i, hi, hw⟩ := h
  obtain ⟨k', hk', h1, h2⟩ := Loc.holds_iff.1 hi
  rcases hk.2.2 i k' hk' with h3 | ⟨_, h3, h4⟩
  · omega
  · rcases hw with hw | hw
    · rw [h3] at hw; cases hw
    · rw [h4] at hw; cases hw

/-- A word destination at the next free slot `FR + slotsIn locs`: every slot-resident variable is
below it. -/
theorem Tl.Ok.word_top {locs : List Loc} (W : List Bool) (hok : SlotsOk locs) :
    (Tl.word (FR + slotsIn locs)).Ok W locs :=
  ⟨Nat.le_add_right _ _, Nat.le_refl _, fun i k' hk => Or.inl (hok.range i k' hk).2⟩

end Slots

end Millipede.Flat
