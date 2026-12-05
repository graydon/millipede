module

public import Millipede.Compile.LowerPlace

@[expose] public section

/-!
# The memory refinement of extern calls with slices

An extern call loads its word arguments into `REXT…` and passes each slice `a[lo..lo+len]` of a
byte array as two words, the address of element `lo` and the length. The bytes of a byte array are
its elements, so the `len` bytes from that address are the viewed elements, and the call record
that Flat builds is the one that Core builds.

There are two case lemmas. `msound_ext` covers a call that only reads its slices, such as
`write(fd, &a[lo..lo+n])`, and leaves the result word at the destination. `msound_extMut` covers a
call that writes one mutable slice, such as `read(fd, &mut a[lo..lo+cap])`. The machine writes at
most `cap` bytes of the reply from the slice's address, which is the array place written with
`vwrite`, and the result word goes to the continuation's variable. `msound_extHi` covers a C
function's call with a second result word, as in `let x := f(a, &mut hi)`, where the machine stores
the reply's second word at the address of the U64 place `hi`.

## Theorem map

The headline theorems are `msound_ext`, `msound_extMut` and `msound_extHi`. They are the
extern-call cases of the lowering's memory refinement theorem `lowerM_sound` in LowerSound.lean,
which proves one case lemma per construct of Core and cites `msound_ext` for `.ext` and the other
two for `.extMut`. Both `.extMut` cases are `msound_extOut`, which runs the call and binds the
result word, given an `ExtMutEffect` that says what the outputs do; `out_write_rel` and
`EArgs.oneOut_spec` supply it for a mutable slice, and `EArgs.hiOut_spec` with `place_set` for a
second-word place.

Both rest on `extArgs_runs`, which runs the argument code of a call and shows that the call record
it builds is the one Core builds. It handles one argument at a time and uses `sliceArg_runs` for
each slice, which in turn uses `bytes_repr_iff` to read a byte array's elements as its bytes.
`ext_reach` adds the extern call itself to `extArgs_runs` for `msound_ext`, and `msound_extOut`
does the same inside its own proof. `out_write_rel` shows that the extern's write into the mutable
slice leaves memory representing the array updated with `vwrite`.

The remaining theorems supply hypotheses. `EArgs.mOk_of` derives the per-slice facts that
`extArgs_runs` needs from the hypotheses of `lowerM_sound`, `EArgs.oneOut_spec` finds the one
mutable slice, `extArgs_noOut` and `extArgs_out` say whether the call record has an output buffer,
and `tick_ext_cost` matches the call's tick to the cost Core charges.

See doc/design/world.md.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

variable {bl : Blocks}

/-! ## Byte arrays -/

theorem u8_encodeBytes (x : UInt8) : Data.encodeBytes x = [x] := by
  show natBytes 1 x.toNat = [x]
  simp [natBytes]

/-- The bytes of a byte array are its elements. -/
theorem bytes_repr_iff {N : Nat} (v : Vector UInt8 N) (B : List UInt8) :
    Data.reprBytes v B ↔ B = v.toList := by
  have e : Data.encodeBytes v = v.toList := by
    show v.toList.flatMap Data.encodeBytes = v.toList
    rw [show (Data.encodeBytes : UInt8 → List UInt8) = fun x => [x] from funext u8_encodeBytes]
    simp
  constructor
  · intro h; rw [Data.reprBytes_canon h, e]
  · intro h; subst h; rw [← e]; exact Data.reprBytes_encode v

theorem arr_u8_size (N : Nat) : (Ty.arr .u8 N).size = N := by
  simp [Ty.size]

/-- `vwrite` within the vector splices the list. -/
theorem vwrite_toList {N : Nat} : ∀ (v : Vector UInt8 N) (lo : Nat) (bs : List UInt8),
    lo + bs.length ≤ N → (vwrite v lo bs).toList = splice v.toList lo bs
  | v, lo, [], _ => by simp [vwrite, splice]
  | v, lo, b :: bs, h => by
    simp only [List.length_cons] at h
    simp only [vwrite]
    rw [vwrite_toList _ _ bs (by omega)]
    simp only [vset, show lo < N by omega, ↓reduceDIte, Vector.toList_set, splice]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.length_append, List.length_take, List.length_set, Vector.length_toList,
        List.length_cons, List.length_drop] at h1 h2
      simp only [List.getElem_append, List.getElem_take, List.getElem_set, List.getElem_cons,
        List.getElem_drop, List.length_take, List.length_set, Vector.length_toList,
        List.length_append, List.length_cons]
      grind

/-! ## What the lowering of the arguments needs -/

/-- An atom reads no variable with a hole. -/
abbrev NoHoleAt {varTypes : List Ty} {t : Ty} (S : List SI) (a : Atom varTypes t) : Prop :=
  ∀ m, a = .var m → (S.getD m.idx default).hole = none

/-- A slice argument that the lowering handles. Its array place is contiguous, lawful and valid,
is accessed respecting every hole, and is not a view as a whole. The slice fits the array, and its
atoms read no variable with a hole. -/
structure SliceOk {varTypes : List Ty} (locs : List Loc) (S : List SI) (env : Env varTypes) {N : Nat}
    (a : Place varTypes (.arr .u8 N)) (lo len : Atom varTypes .usize) : Prop where
  contig : a.contig = true
  lawful : a.Lawful
  ok : a.ok env
  fit : (lo.denote env).toNat + (len.denote env).toNat ≤ N
  nh : a.NH S
  ext : a.ExtOk S
  lo : NoHoleAt S lo
  len : NoHoleAt S len
  /-- The array is in memory, not in frame slots. -/
  ns : (locs.getD a.root default).isSlot = false

/-- A U64 output place that the lowering handles, which receives a C function's second result
word. It is contiguous, lawful and valid, is accessed respecting every hole, is not a view as a
whole, and lives in memory, so the machine can store the word at its address. This is proof-only
evidence. -/
structure WordOutOk {varTypes : List Ty} (locs : List Loc) (S : List SI) (env : Env varTypes)
    (p : Place varTypes .u64) : Prop where
  /-- the place is contiguous -/
  contig : p.contig = true
  /-- the place is lawful -/
  lawful : p.Lawful
  /-- the place's indices are valid -/
  ok : p.ok env
  /-- the place respects every hole -/
  nh : p.NH S
  /-- the place is not a view as a whole -/
  ext : p.ExtOk S
  /-- the place's root is in memory, not in frame slots -/
  ns : (locs.getD p.root default).isSlot = false

/-- The arguments of an extern call satisfy what the lowering needs, which is `SliceOk` for each
slice and `WordOutOk` for each U64 output place. -/
def _root_.Millipede.EArgs.MOk {varTypes : List Ty} (locs : List Loc) (S : List SI) (env : Env varTypes) :
    {ps : List ExtParam} → EArgs varTypes ps → Prop
  | _, .nil => True
  | _, .word a as => NoHoleAt S a ∧ as.MOk locs S env
  | _, .bufIn (.const _) as => as.MOk locs S env
  | _, .bufIn (.slice a lo len) as => SliceOk locs S env a lo len ∧ as.MOk locs S env
  | _, .bufOut as => as.MOk locs S env
  | _, .sliceOut a lo cap as => SliceOk locs S env a lo cap ∧ as.MOk locs S env
  | _, .wordOut p as => WordOutOk locs S env p ∧ as.MOk locs S env

/-- The facts the term-level hypotheses give about an extern call's arguments. -/
theorem _root_.Millipede.EArgs.mOk_of {varTypes : List Ty} {locs : List Loc} {S : List SI} {env : Env varTypes}
    {P : Nat → Bool} {ps : List ExtParam} (as : EArgs varTypes ps)
    (hA : ∀ i H, (S.getD i default).hole = some H → as.Avoids i ⟨true, H.path⟩)
    (hL : as.Lawful) (hok : as.ok env) (hm : as.memOk = true) (hV : VS S P)
    (hP : ∀ i, P i = true → as.VSafe i = true)
    (hna : ∀ i, (locs.getD i default).isSlot = true → as.noAddr i = true) : as.MOk locs S env := by
  induction as with
  | nil => trivial
  | word a as ih =>
    exact ⟨a.noHole fun i H h => (hA i H h).1, ih (fun i H h => (hA i H h).2) hL hok hm
      (fun i h => by have := hP i h; simp only [EArgs.VSafe, Bool.and_eq_true] at this; exact this.2)
      fun i h => by simpa [EArgs.noAddr] using hna i h⟩
  | bufIn b as ih =>
    cases b with
    | const => exact ih hA hL hok hm hP fun i h => by simpa [EArgs.noAddr] using hna i h
    | slice a lo len =>
      simp only [EArgs.memOk, Bool.and_eq_true] at hm
      refine ⟨⟨hm.1, hL.1, hok.1.1, hok.1.2, a.nh_of .read fun i H h => (hA i H h).2.2.1,
        VS.place a hV fun i h => Place.VSafe_isVarAt (by
          have := hP i h; simp only [EArgs.VSafe, Bool.and_eq_true] at this; exact this.1.1.1),
        lo.noHole fun i H h => (hA i H h).1, len.noHole fun i H h => (hA i H h).2.1, ?_⟩,
        ih (fun i H h => (hA i H h).2.2.2) hL.2 hok.2 hm.2 (fun i h => by
          have := hP i h; simp only [EArgs.VSafe, Bool.and_eq_true] at this; exact this.2)
          fun i h => by have := hna i h; simp only [EArgs.noAddr, Bool.and_eq_true] at this; exact this.2⟩
      cases h : (locs.getD a.root default).isSlot
      · rfl
      · have := hna _ h; simp [EArgs.noAddr] at this
  | bufOut as ih => exact ih hA hL hok hm hP fun i h => by simpa [EArgs.noAddr] using hna i h
  | sliceOut a lo cap as ih =>
    simp only [EArgs.memOk, Bool.and_eq_true] at hm
    refine ⟨⟨hm.1, hL.1, hok.1.1, hok.1.2, a.nh_of .write fun i H h => (hA i H h).2.2.1,
      VS.place a hV fun i h => Place.VSafe_isVarAt (by
        have := hP i h; simp only [EArgs.VSafe, Bool.and_eq_true] at this; exact this.1.1.1),
      lo.noHole fun i H h => (hA i H h).1, cap.noHole fun i H h => (hA i H h).2.1, ?_⟩,
      ih (fun i H h => (hA i H h).2.2.2) hL.2 hok.2 hm.2 (fun i h => by
        have := hP i h; simp only [EArgs.VSafe, Bool.and_eq_true] at this; exact this.2)
        fun i h => by have := hna i h; simp only [EArgs.noAddr, Bool.and_eq_true] at this; exact this.2⟩
    cases h : (locs.getD a.root default).isSlot
    · rfl
    · have := hna _ h; simp [EArgs.noAddr] at this
  | wordOut p as ih =>
    simp only [EArgs.memOk, Bool.and_eq_true] at hm
    refine ⟨⟨hm.1, hL.1, hok.1, p.nh_of .write fun i H h => (hA i H h).1,
      VS.place p hV fun i h => Place.VSafe_isVarAt (by
        have := hP i h; simp only [EArgs.VSafe, Bool.and_eq_true] at this; exact this.1), ?_⟩,
      ih (fun i H h => (hA i H h).2) hL.2 hok.2 hm.2 (fun i h => by
        have := hP i h; simp only [EArgs.VSafe, Bool.and_eq_true] at this; exact this.2)
        fun i h => by have := hna i h; simp only [EArgs.noAddr, Bool.and_eq_true] at this; exact this.2⟩
    cases h : (locs.getD p.root default).isSlot
    · rfl
    · have := hna _ h; simp [EArgs.noAddr] at this

/-- The address of the first mutable slice of an extern call, which is element `lo` of its array
place. -/
def _root_.Millipede.EArgs.outAddr {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    {ps : List ExtParam} → EArgs varTypes ps → Option Nat
  | _, .nil => none
  | _, .word _ as => as.outAddr S env
  | _, .bufIn _ as => as.outAddr S env
  | _, .bufOut as => as.outAddr S env
  | _, .sliceOut a lo _ _ => some (placeA a S env + (lo.denote env).toNat)
  | _, .wordOut _ as => as.outAddr S env

/-- The address of the first U64 output place of an extern call. -/
def _root_.Millipede.EArgs.hiAddr {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    {ps : List ExtParam} → EArgs varTypes ps → Option Nat
  | _, .nil => none
  | _, .word _ as => as.hiAddr S env
  | _, .bufIn _ as => as.hiAddr S env
  | _, .bufOut as => as.hiAddr S env
  | _, .sliceOut _ _ _ as => as.hiAddr S env
  | _, .wordOut p _ => some (placeA p S env)

/-! ## The one mutable slice of `extMut` -/

theorem _root_.Millipede.EArgs.fill_noOut {varTypes : List Ty} {ps : List ExtParam} (as : EArgs varTypes ps)
    (h1 : as.noOut = true) (h2 : as.noBufOut = true) (env : Env varTypes) :
    ∀ (env' : Env varTypes) (bss : List (List UInt8)) (hi : UInt64), as.fill env env' bss hi = env' := by
  induction as with
  | nil => intros; rfl
  | word _ _ ih | bufIn _ _ ih => exact ih h1 h2
  | bufOut => simp [EArgs.noBufOut] at h2
  | sliceOut | wordOut => simp [EArgs.noOut] at h1

theorem _root_.Millipede.EArgs.outCaps_noOut {varTypes : List Ty} {ps : List ExtParam} (as : EArgs varTypes ps)
    (h1 : as.noOut = true) (h2 : as.noBufOut = true) (env : Env varTypes) : as.outCaps env = [] := by
  induction as with
  | nil => rfl
  | word _ _ ih | bufIn _ _ ih => exact ih h1 h2
  | bufOut => simp [EArgs.noBufOut] at h2
  | sliceOut | wordOut => simp [EArgs.noOut] at h1

/-- The facts about the one mutable slice of an extern call whose only output buffer is a mutable
slice. They give its address, its capacity, and what writing the reply does to the environment. -/
theorem _root_.Millipede.EArgs.oneOut_spec {varTypes : List Ty} {locs : List Loc} {S : List SI} {env : Env varTypes}
    {W : List Bool} {ps : List ExtParam} (as : EArgs varTypes ps) (h1 : as.oneOut = true)
    (hM : as.MOk locs S env) (hW : as.outW W) :
    ∃ (N : Nat) (a : Place varTypes (.arr .u8 N)) (lo cap : Atom varTypes .usize), SliceOk locs S env a lo cap ∧
      W.getD a.root false = true ∧
      as.outAddr S env = some (placeA a S env + (lo.denote env).toNat) ∧
      as.outCaps env = [(cap.denote env).toNat] ∧
      ∀ bss hi, as.fill env env bss hi = a.set env (vwrite (a.get env) (lo.denote env).toNat (bss.headD [])) := by
  induction as with
  | nil | wordOut => simp [EArgs.oneOut] at h1
  | word _ _ ih => exact ih h1 hM.2 hW
  | bufIn b _ ih => cases b <;> first | exact ih h1 hM hW | exact ih h1 hM.2 hW
  | bufOut => simp [EArgs.oneOut] at h1
  | sliceOut a lo cap as _ =>
    simp only [EArgs.oneOut, Bool.and_eq_true] at h1
    refine ⟨_, a, lo, cap, hM.1, hW.1, rfl, ?_, fun bss hi => ?_⟩
    · simp [EArgs.outCaps, as.outCaps_noOut h1.1 h1.2]
    · simp only [EArgs.fill]; exact as.fill_noOut h1.1 h1.2 _ _ _ _

/-- The facts about the one U64 output place of an extern call whose only output is that place.
They give its address and what writing the reply's second word does to the environment. -/
theorem _root_.Millipede.EArgs.hiOut_spec {varTypes : List Ty} {locs : List Loc} {S : List SI} {env : Env varTypes}
    {W : List Bool} {ps : List ExtParam} (as : EArgs varTypes ps) (h1 : as.hiOut = true)
    (hM : as.MOk locs S env) (hW : as.outW W) :
    ∃ p : Place varTypes .u64, WordOutOk locs S env p ∧ W.getD p.root false = true ∧
      as.hiAddr S env = some (placeA p S env) ∧ as.outCaps env = [] ∧
      ∀ bss hi, as.fill env env bss hi = p.set env hi := by
  induction as with
  | nil | bufOut | sliceOut => simp [EArgs.hiOut] at h1
  | word _ _ ih => exact ih h1 hM.2 hW
  | bufIn b _ ih => cases b <;> first | exact ih h1 hM hW | exact ih h1 hM.2 hW
  | wordOut p as _ =>
    simp only [EArgs.hiOut, Bool.and_eq_true] at h1
    refine ⟨p, hM.1, hW.1, rfl, ?_, fun bss hi => ?_⟩
    · simp [EArgs.outCaps, as.outCaps_noOut h1.1 h1.2]
    · simp only [EArgs.fill]; exact as.fill_noOut h1.1 h1.2 _ _ _ _

/-! ## Running the argument code -/

/-- The bytes an extern reads from memory are `rd`. -/
theorem heap_read_eq (h : Heap) : ∀ (A n : Nat), h.read (UInt64.ofNat A) n = rd h A n
  | _, 0 => rfl
  | A, n + 1 => by
    simp only [rd]
    rw [← heap_read_eq h (A + 1) n]
    simp only [Heap.read, List.range_succ_eq_map, List.map_cons, List.map_map, ofNat_add_ofNat,
      Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [show A + (i + 1) = A + 1 + i by omega]

/-- The memory buffers' coverage reads only the running, suspended and lent blocks. -/
theorem ExtAccIn.congr {b b' : Blocks} {f : Frame} (hc : b'.cur = b.cur) (hs : b'.saved = b.saved)
    (hln : b'.lent = b.lent) (as : List ExtArg) (h : ExtAccIn b f as) : ExtAccIn b' f as := by
  induction as with
  | nil => trivial
  | cons a as ih =>
    cases a <;> simp only [ExtAccIn] at h ⊢
    all_goals first | exact ih h | exact ⟨h.1.congr hc hs hln, ih h.2⟩

/-! ## The call site of an extern call -/

/-- What the argument code of one extern call starts from, in a function whose variables have the
types `varTypes`. This is data, the inputs of one call site. -/
structure ArgCall (varTypes : List Ty) where
  /-- the kinds of the extern's parameters: word, input buffer, output buffer or mutable slice -/
  params : List ExtParam
  /-- the call's arguments, one for each parameter -/
  args : EArgs varTypes params
  /-- the values of the calling function's variables -/
  env : Env varTypes
  /-- the memory, which the argument code reads but does not change -/
  heap : Heap
  /-- the frame slots when the argument code starts -/
  frame : Frame
  /-- the first of the consecutive slots that receive the argument words -/
  firstSlot : Nat

/-- The state just before the argument code of `call` runs is one it can run from: the argument
slots lie between the scratch slots and the variables' slots, the frame base is in its slot, the
variables' values are represented, and every slice is one the lowering handles. This is
proof-only evidence: each field is a fact that the call site establishes. -/
structure ExtArgsEntry {varTypes : List Ty} (shape : FrameShape) (call : ArgCall varTypes) :
    Prop where
  /-- the argument slots start above the scratch slot `RX` -/
  afterScratch : RX < call.firstSlot
  /-- the argument words fit below `FR`, where the slot-resident variables start -/
  fits : call.firstSlot + call.args.wordCount ≤ FR
  /-- slot `BP` holds the frame base -/
  basePtr : call.frame BP = UInt64.ofNat shape.frameBase
  /-- memory represents the values of the variables that live in memory -/
  heapRep : MEnvRel call.heap shape.frameBase call.env shape.locations shape.slotInfo
  /-- the frame slots represent the values of the slot-resident variables -/
  frameRep : FEnvRel call.frame call.env shape.locations shape.slotInfo
  /-- every slice argument is one the lowering handles -/
  argsOk : call.args.MOk shape.locations shape.slotInfo call.env

/-- The argument code `out.code` of `call` has run to the frame `frame'` and built the call record
`out.record` that the extern call will read, and the record describes the Core call. This is
proof-only evidence. -/
structure ExtArgsExit {varTypes : List Ty} (run : RunSetting) (bl : Blocks) (shape : FrameShape)
    (call : ArgCall varTypes)
    (out : ExtArgsOut) (frame' : Frame) : Prop where
  /-- the code runs from `call.frame` to `frame'`, leaves memory as it was and keeps the slots
  from `FR` on -/
  runs : Runs run bl out.code call.frame call.heap frame' call.heap
  /-- below the first argument slot, only the scratch slots `RA` and `RX` change -/
  keepsBelow : ∀ y, y < call.firstSlot → y ≠ RA → y ≠ RX → frame' y = call.frame y
  /-- the record's words are the Core call's words -/
  words : extWords frame' out.record = call.args.words call.env
  /-- the bytes that the record's input buffers point at are the Core call's input bytes -/
  bytesIn : extBytes call.heap frame' out.record = call.args.bytesIn call.env
  /-- the record's output capacities are the Core call's -/
  outCaps : extCaps frame' out.record = call.args.outCaps call.env
  /-- the record's memory buffers lie in the span -/
  inSpan : ExtAccIn bl frame' out.record
  /-- the record's output buffer in memory, if any, is at the first mutable slice's address -/
  outAddr : ∀ addrOp capOp, extOutArg out.record = some (addrOp, capOp) →
    ∃ addr, call.args.outAddr shape.slotInfo call.env = some addr ∧
      addrOp.eval frame' = UInt64.ofNat addr
  /-- the record's second-word destination, if any, is the address of the first U64 output
  place -/
  hiAddr : ∀ hiOp, extHiArg out.record = some hiOp →
    ∃ addr, call.args.hiAddr shape.slotInfo call.env = some addr ∧
      hiOp.eval frame' = UInt64.ofNat addr

/-- A slice argument puts the address of element `lo` in slot `x` and the length in `x + 1`, and
only `RA`, `RX` and those two slots change. -/
theorem sliceArg_runs (run : RunSetting) {varTypes : List Ty} {N : Nat} (a : Place varTypes (.arr .u8 N))
    (lo len : Atom varTypes .usize)
    {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap}
    {x : Nat} (hx : RX < x) (hxF : x + 1 < FR) (hf : f BP = UInt64.ofNat bp)
    (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hl : Lay bp n varTypes locs S W) (hs : SliceOk locs S env a lo len)
    (hnL : bl.Covers bp (bp + n))
    (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f', Runs run bl (extArgs.sliceArg a lo len locs x) f h f' h ∧
      (∀ y, y < x → y ≠ RA → y ≠ RX → f' y = f y) ∧
      f' x = UInt64.ofNat (placeA a S env + (lo.denote env).toNat) ∧
      f' (x + 1) = len.denote env ∧ bl.Covers (placeA a S env) (placeA a S env + N) ∧
      rd h (placeA a S env) N = (a.get env).toList := by
  obtain ⟨f₁, hr₁, hb₁, ha₁, hx₁⟩ := placeAddr_runs (run := run) a hs.contig hf henv hfe hl hs.nh.1 hs.lawful hnL hnU hab hsep
  obtain ⟨f₂, hr₂, hb₂, ha₂, hx₂⟩ := elemAddr_runs (run := run) lo Ty.u8.size _ (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hs.lo hnL hnU hab hsep
  have hg := place_get a hs.contig hs.lawful hs.ok henv hl hs.nh.2 hs.ext hs.ns
  rw [arr_u8_size] at hg
  have hx0 : BP ≠ x := by unfold BP RX at *; omega
  have hxa : RA ≠ x := by unfold RA RX at *; omega
  have hbf : (f₂.set x (f₂ RA)) BP = UInt64.ofNat bp := by
    rw [Frame.set_ne _ _ hx0, hb₂, hb₁, hf]
  refine ⟨_, Runs.seq (Runs.seq hr₁ hr₂) (Runs.seq (Runs.mov _ _ _ _ (by omega))
      (atomWord_usize len (x + 1) hbf henv (hfe.keep fun y hy => by
        rw [Frame.set_ne _ _ (by omega)]; exact (hr₂.keep y hy).trans (hr₁.keep y hy))
        hl hs.len hnL hnU hab hsep hxF)), fun y hy h1 h2 => ?_, ?_, ?_,
    by have := place_cov a hs.contig hs.lawful hs.ok henv hl hs.ext hab; rwa [arr_u8_size] at this,
    (bytes_repr_iff _ _).1 hg⟩
  · simp only [eval_slot]
    rw [Frame.set_ne _ _ (by omega), Frame.set_ne _ _ (by omega), hx₂ y h1 h2, hx₁ y h1 h2]
  · simp only [eval_slot]
    rw [Frame.set_ne _ _ (by omega), Frame.set_same, ha₂]
    simp [Ty.size]
  · simp [Frame.set_same]

/-- The claim of `extArgs_runs` for one call: the call's argument code runs to a frame where
`ExtArgsExit` holds. -/
def ExtArgsRuns (run : RunSetting) (bl : Blocks) {varTypes : List Ty} (shape : FrameShape) (call : ArgCall varTypes) :
    Prop :=
  ∃ frame' : Frame, ExtArgsExit run bl shape call (extArgs call.args shape.locations call.firstSlot) frame'

/-- A word argument stores the atom's word in the first slot and the rest run from the next slot, so
the argument code runs to its exit state when the rest's does. -/
theorem extArgs_word_runs (run : RunSetting) {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) {env : Env varTypes} {heap : Heap}
    {frame : Frame} {firstSlot : Nat} {ps : List ExtParam} {rest : EArgs varTypes ps}
    (ih : ∀ (frame : Frame) (firstSlot : Nat), ExtArgsEntry shape ⟨ps, rest, env, heap, frame, firstSlot⟩ →
      ExtArgsRuns run bl shape ⟨ps, rest, env, heap, frame, firstSlot⟩) {a : Atom varTypes .u64}
    (entry : ExtArgsEntry shape ⟨.word :: ps, .word a rest, env, heap, frame, firstSlot⟩) :
    ExtArgsRuns run bl shape ⟨.word :: ps, .word a rest, env, heap, frame, firstSlot⟩ := by
  have noWrap : shape.frameBase + shape.frameBytes ≤ UInt64.size := by
    have := layout.noWrap; have := layout.fits; omega
  -- A word argument: store the atom's word in `firstSlot`, then run the rest from the next slot.
  have afterScratch : RX < firstSlot := entry.afterScratch
  have fits := entry.fits
  simp only [EArgs.wordCount] at fits
  have baseNe : BP ≠ firstSlot := by unfold BP RX at *; omega
  -- the rest starts at the next slot, on the frame that holds the word
  obtain ⟨frame', restExit⟩ := ih (frame.set firstSlot (a.denote env)) (firstSlot + 1)
    { afterScratch := by dsimp only; omega, fits := by dsimp only; omega
      basePtr := by dsimp only; rw [Frame.set_ne _ _ baseNe]; exact entry.basePtr
      heapRep := entry.heapRep
      frameRep := entry.frameRep.keep (Frame.set_keep frame _ (by omega))
      argsOk := entry.argsOk.2 }
  -- the rest changes no slot below its first, except the scratch slots
  have restKeeps : ∀ y, y < firstSlot + 1 → y ≠ RA → y ≠ RX →
      frame' y = frame.set firstSlot (a.denote env) y := restExit.keepsBelow
  -- the rest writes only above `firstSlot`, so the word is still there at the end
  have wordKept : frame' firstSlot = a.denote env := by
    rw [restKeeps firstSlot (by omega) (by unfold RA RX at *; omega) (by unfold RX at *; omega)]
    simp [Frame.set]
  refine ⟨frame', Runs.seq (atomWord_u64 a firstSlot entry.basePtr entry.heapRep entry.frameRep
      layout.lay entry.argsOk.1 layout.inSpan noWrap layout.live layout.sep (by omega)) restExit.runs,
    fun y (hy : y < firstSlot) notRA notRX => by
      rw [restKeeps y (by omega) notRA notRX, Frame.set_ne _ _ (by omega)],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the record gains the word's slot in front; the other four facts are the rest's
  · simp only [extArgs, extWords, eval_slot, EArgs.words, restExit.words, wordKept]
  · simpa [extArgs, extBytes, EArgs.bytesIn] using restExit.bytesIn
  · simpa [extArgs, extCaps, EArgs.outCaps] using restExit.outCaps
  · simpa [extArgs, ExtAccIn] using restExit.inSpan
  · intro addrOp capOp isOut
    simp only [extArgs, extOutArg] at isOut
    simpa [EArgs.outAddr] using restExit.outAddr addrOp capOp isOut
  · intro hiOp isHi
    simp only [extArgs, extHiArg] at isHi
    simpa [EArgs.hiAddr] using restExit.hiAddr hiOp isHi

/-- A constant input buffer adds no code and puts its bytes in the record, so the argument code runs
to its exit state when the rest's does. -/
theorem extArgs_const_runs (run : RunSetting) {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) {env : Env varTypes} {heap : Heap}
    {frame : Frame} {firstSlot : Nat} {ps : List ExtParam} {rest : EArgs varTypes ps}
    (ih : ∀ (frame : Frame) (firstSlot : Nat), ExtArgsEntry shape ⟨ps, rest, env, heap, frame, firstSlot⟩ →
      ExtArgsRuns run bl shape ⟨ps, rest, env, heap, frame, firstSlot⟩) {bs : List UInt8}
    (entry : ExtArgsEntry shape ⟨.bufIn :: ps, .bufIn (.const bs) rest, env, heap, frame, firstSlot⟩) :
    ExtArgsRuns run bl shape ⟨.bufIn :: ps, .bufIn (.const bs) rest, env, heap, frame, firstSlot⟩ := by
  have noWrap : shape.frameBase + shape.frameBytes ≤ UInt64.size := by
    have := layout.noWrap; have := layout.fits; omega
  -- A constant input buffer: no code, and the record gains the bytes themselves.
  -- the rest starts at the same slot and frame
  obtain ⟨frame', restExit⟩ := ih frame firstSlot
    { afterScratch := entry.afterScratch, fits := by simpa [EArgs.wordCount] using entry.fits
      basePtr := entry.basePtr, heapRep := entry.heapRep, frameRep := entry.frameRep
      argsOk := entry.argsOk }
  refine ⟨frame', restExit.runs, restExit.keepsBelow, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [extArgs, extWords, EArgs.words] using restExit.words
  · simp [extArgs, extBytes, EArgs.bytesIn, Buf.denote, restExit.bytesIn]
  · simpa [extArgs, extCaps, EArgs.outCaps] using restExit.outCaps
  · simpa [extArgs, ExtAccIn] using restExit.inSpan
  · intro addrOp capOp isOut
    simp only [extArgs, extOutArg] at isOut
    simpa [EArgs.outAddr] using restExit.outAddr addrOp capOp isOut
  · intro hiOp isHi
    simp only [extArgs, extHiArg] at isHi
    simpa [EArgs.hiAddr] using restExit.hiAddr hiOp isHi

/-- An input slice stores its address and length in two slots and the rest run after them, so the
argument code runs to its exit state when the rest's does; the bytes from the address are the
slice's elements. -/
theorem extArgs_slice_runs (run : RunSetting) {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) {env : Env varTypes} {heap : Heap}
    {frame : Frame} {firstSlot : Nat} {ps : List ExtParam} {rest : EArgs varTypes ps}
    (ih : ∀ (frame : Frame) (firstSlot : Nat), ExtArgsEntry shape ⟨ps, rest, env, heap, frame, firstSlot⟩ →
      ExtArgsRuns run bl shape ⟨ps, rest, env, heap, frame, firstSlot⟩) {n : Nat} {arr : Place varTypes (.arr .u8 n)} {lo len : Atom varTypes .usize}
    (entry : ExtArgsEntry shape ⟨.bufIn :: ps, .bufIn (.slice arr lo len) rest, env, heap, frame, firstSlot⟩) :
    ExtArgsRuns run bl shape ⟨.bufIn :: ps, .bufIn (.slice arr lo len) rest, env, heap, frame, firstSlot⟩ := by
  have noWrap : shape.frameBase + shape.frameBytes ≤ UInt64.size := by
    have := layout.noWrap; have := layout.fits; omega
  -- An input slice: store its address and length in two slots, then run the rest after them.
  have afterScratch : RX < firstSlot := entry.afterScratch
  have fits := entry.fits
  simp only [EArgs.wordCount] at fits
  obtain ⟨frameMid, sliceRuns, sliceKeeps, addrSlot, lenSlot, inFrame, sliceBytes⟩ :=
    sliceArg_runs run arr lo len afterScratch (by omega) entry.basePtr entry.heapRep
      entry.frameRep layout.lay entry.argsOk.1 layout.inSpan noWrap layout.live layout.sep
  -- the slice's code writes above `BP`, so the frame base is still in its slot
  have baseMid : frameMid BP = UInt64.ofNat shape.frameBase := by
    rw [sliceKeeps BP (by unfold BP RX at *; omega) (by decide) (by decide), entry.basePtr]
  -- the rest starts two slots on, on the frame that holds the address and the length
  obtain ⟨frame', restExit⟩ := ih frameMid (firstSlot + 2)
    { afterScratch := by dsimp only; omega, fits := by dsimp only; omega, basePtr := baseMid
      heapRep := entry.heapRep, frameRep := entry.frameRep.keep sliceRuns.keep
      argsOk := entry.argsOk.2 }
  -- the rest changes no slot below its first, except the scratch slots
  have restKeeps :
      ∀ y, y < firstSlot + 2 → y ≠ RA → y ≠ RX → frame' y = frameMid y :=
    restExit.keepsBelow
  -- the rest writes only above the two slots, so the address and the length survive
  have addrKept : frame' firstSlot = frameMid firstSlot :=
    restKeeps firstSlot (by omega) (by unfold RA RX at *; omega) (by unfold RX at *; omega)
  have lenKept : frame' (firstSlot + 1) = frameMid (firstSlot + 1) :=
    restKeeps (firstSlot + 1) (by omega) (by unfold RA RX at *; omega)
      (by unfold RX at *; omega)
  -- the slice fits its array and the frame; `dsimp only` reads the variables through the call
  have fit := entry.argsOk.1.fit
  dsimp only at fit inFrame
  refine ⟨frame', Runs.seq sliceRuns restExit.runs,
    fun y (hy : y < firstSlot) notRA notRX => by
    rw [restKeeps y (by omega) notRA notRX, sliceKeeps y (by omega) notRA notRX],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [extArgs, extWords, EArgs.words] using restExit.words
  -- the bytes read from the slice's address are the viewed elements
  · simp only [extArgs, extBytes, EArgs.bytesIn, Buf.denote, eval_slot, addrKept, lenKept,
      addrSlot, lenSlot, heap_read_eq, restExit.bytesIn]
    rw [rd_slice heap _ _ _ _ fit, sliceBytes]; rfl
  · simpa [extArgs, extCaps, EArgs.outCaps] using restExit.outCaps
  -- the slice lies inside the array, which lies in a live block
  · simp only [extArgs, ExtAccIn, eval_slot, addrKept, lenKept, addrSlot, lenSlot]
    refine ⟨?_, restExit.inSpan⟩
    -- the slice is a sub-range of the array, which is covered and ends below `2^64`
    have := inFrame.lt layout.sep
    exact acc_ofNat (inFrame.mono (by omega) (by omega)) (by simp only [UInt64.size]; omega)
  · intro addrOp capOp isOut
    simp only [extArgs, extOutArg] at isOut
    simpa [EArgs.outAddr] using restExit.outAddr addrOp capOp isOut
  · intro hiOp isHi
    simp only [extArgs, extHiArg] at isHi
    simpa [EArgs.hiAddr] using restExit.hiAddr hiOp isHi

/-- An output buffer outside memory adds no code and puts its capacity in the record, so the
argument code runs to its exit state when the rest's does. -/
theorem extArgs_bufOut_runs (run : RunSetting) {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) {env : Env varTypes} {heap : Heap}
    {frame : Frame} {firstSlot : Nat} {ps : List ExtParam} {rest : EArgs varTypes ps}
    (ih : ∀ (frame : Frame) (firstSlot : Nat), ExtArgsEntry shape ⟨ps, rest, env, heap, frame, firstSlot⟩ →
      ExtArgsRuns run bl shape ⟨ps, rest, env, heap, frame, firstSlot⟩) {cap : Nat}
    (entry : ExtArgsEntry shape ⟨(.bufOut cap) :: ps, .bufOut rest, env, heap, frame, firstSlot⟩) :
    ExtArgsRuns run bl shape ⟨(.bufOut cap) :: ps, .bufOut rest, env, heap, frame, firstSlot⟩ := by
  have noWrap : shape.frameBase + shape.frameBytes ≤ UInt64.size := by
    have := layout.noWrap; have := layout.fits; omega
  -- An output buffer outside memory: no code, and the record gains its capacity.
  -- the rest starts at the same slot and frame
  obtain ⟨frame', restExit⟩ := ih frame firstSlot
    { afterScratch := entry.afterScratch, fits := by simpa [EArgs.wordCount] using entry.fits
      basePtr := entry.basePtr, heapRep := entry.heapRep, frameRep := entry.frameRep
      argsOk := entry.argsOk }
  refine ⟨frame', restExit.runs, restExit.keepsBelow, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [extArgs, extWords, EArgs.words] using restExit.words
  · simpa [extArgs, extBytes, EArgs.bytesIn] using restExit.bytesIn
  · simp [extArgs, extCaps, EArgs.outCaps, restExit.outCaps]
  · simpa [extArgs, ExtAccIn] using restExit.inSpan
  · intro addrOp capOp isOut
    simp only [extArgs, extOutArg] at isOut
    simpa [EArgs.outAddr] using restExit.outAddr addrOp capOp isOut
  · intro hiOp isHi
    simp only [extArgs, extHiArg] at isHi
    simpa [EArgs.hiAddr] using restExit.hiAddr hiOp isHi

/-- A mutable slice is stored as an input slice is and is the record's output buffer, so the
argument code runs to its exit state when the rest's does. -/
theorem extArgs_sliceOut_runs (run : RunSetting) {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) {env : Env varTypes} {heap : Heap}
    {frame : Frame} {firstSlot : Nat} {ps : List ExtParam} {rest : EArgs varTypes ps}
    (ih : ∀ (frame : Frame) (firstSlot : Nat), ExtArgsEntry shape ⟨ps, rest, env, heap, frame, firstSlot⟩ →
      ExtArgsRuns run bl shape ⟨ps, rest, env, heap, frame, firstSlot⟩) {n : Nat} {arr : Place varTypes (.arr .u8 n)} {lo cap : Atom varTypes .usize}
    (entry : ExtArgsEntry shape ⟨.sliceOut :: ps, .sliceOut arr lo cap rest, env, heap, frame, firstSlot⟩) :
    ExtArgsRuns run bl shape ⟨.sliceOut :: ps, .sliceOut arr lo cap rest, env, heap, frame, firstSlot⟩ := by
  have noWrap : shape.frameBase + shape.frameBytes ≤ UInt64.size := by
    have := layout.noWrap; have := layout.fits; omega
  -- A mutable slice: stored as an input slice is, and the record's output buffer is this slice.
  have afterScratch : RX < firstSlot := entry.afterScratch
  have fits := entry.fits
  simp only [EArgs.wordCount] at fits
  obtain ⟨frameMid, sliceRuns, sliceKeeps, addrSlot, capSlot, inFrame, -⟩ :=
    sliceArg_runs run arr lo cap afterScratch (by omega) entry.basePtr entry.heapRep
      entry.frameRep layout.lay entry.argsOk.1 layout.inSpan noWrap layout.live layout.sep
  -- the slice's code writes above `BP`, so the frame base is still in its slot
  have baseMid : frameMid BP = UInt64.ofNat shape.frameBase := by
    rw [sliceKeeps BP (by unfold BP RX at *; omega) (by decide) (by decide), entry.basePtr]
  -- the rest starts two slots on, on the frame that holds the address and the capacity
  obtain ⟨frame', restExit⟩ := ih frameMid (firstSlot + 2)
    { afterScratch := by dsimp only; omega, fits := by dsimp only; omega, basePtr := baseMid
      heapRep := entry.heapRep, frameRep := entry.frameRep.keep sliceRuns.keep
      argsOk := entry.argsOk.2 }
  -- the rest changes no slot below its first, except the scratch slots, so the address and the
  -- capacity survive
  have restKeeps : ∀ y, y < firstSlot + 2 → y ≠ RA → y ≠ RX → frame' y = frameMid y :=
    restExit.keepsBelow
  have addrKept : frame' firstSlot = frameMid firstSlot :=
    restKeeps firstSlot (by omega) (by unfold RA RX at *; omega) (by unfold RX at *; omega)
  have capKept : frame' (firstSlot + 1) = frameMid (firstSlot + 1) :=
    restKeeps (firstSlot + 1) (by omega) (by unfold RA RX at *; omega)
      (by unfold RX at *; omega)
  -- the slice fits its array and the frame; `dsimp only` reads the variables through the call
  have fit := entry.argsOk.1.fit
  dsimp only at fit inFrame
  refine ⟨frame', Runs.seq sliceRuns restExit.runs, fun y (hy : y < firstSlot) notRA notRX => by
    rw [restKeeps y (by omega) notRA notRX, sliceKeeps y (by omega) notRA notRX],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [extArgs, extWords, EArgs.words] using restExit.words
  · simpa [extArgs, extBytes, EArgs.bytesIn] using restExit.bytesIn
  · simp [extArgs, extCaps, EArgs.outCaps, restExit.outCaps, capKept, capSlot]
  · simp only [extArgs, ExtAccIn, eval_slot, addrKept, capKept, addrSlot, capSlot]
    refine ⟨?_, restExit.inSpan⟩
    -- the slice is a sub-range of the array, which is covered and ends below `2^64`
    have := inFrame.lt layout.sep
    exact acc_ofNat (inFrame.mono (by omega) (by omega)) (by simp only [UInt64.size]; omega)
  -- the output buffer is this slice, whose address is in `firstSlot`
  · intro addrOp capOp isOut
    simp only [extArgs, extOutArg, Option.some.injEq, Prod.mk.injEq] at isOut
    obtain ⟨rfl, rfl⟩ := isOut
    exact ⟨_, rfl, by rw [eval_slot, addrKept, addrSlot]⟩
  · intro hiOp isHi
    simp only [extArgs, extHiArg] at isHi
    simpa [EArgs.hiAddr] using restExit.hiAddr hiOp isHi

/-- A U64 output place puts its address in the first slot and is the record's second-word
destination, so the argument code runs to its exit state when the rest's does. -/
theorem extArgs_wordOut_runs (run : RunSetting) {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) {env : Env varTypes} {heap : Heap}
    {frame : Frame} {firstSlot : Nat} {ps : List ExtParam} {rest : EArgs varTypes ps}
    (ih : ∀ (frame : Frame) (firstSlot : Nat), ExtArgsEntry shape ⟨ps, rest, env, heap, frame, firstSlot⟩ →
      ExtArgsRuns run bl shape ⟨ps, rest, env, heap, frame, firstSlot⟩) {place : Place varTypes .u64}
    (entry : ExtArgsEntry shape ⟨.wordOut :: ps, .wordOut place rest, env, heap, frame, firstSlot⟩) :
    ExtArgsRuns run bl shape ⟨.wordOut :: ps, .wordOut place rest, env, heap, frame, firstSlot⟩ := by
  have noWrap : shape.frameBase + shape.frameBytes ≤ UInt64.size := by
    have := layout.noWrap; have := layout.fits; omega
  have afterScratch : RX < firstSlot := entry.afterScratch
  have fits := entry.fits
  simp only [EArgs.wordCount] at fits
  have ok : WordOutOk shape.locations shape.slotInfo env place := entry.argsOk.1
  -- the place's address goes to `RA`, then to `firstSlot`
  obtain ⟨f₁, addrRuns, base₁, addr₁, keep₁⟩ := placeAddr_runs (run := run) place ok.contig
    entry.basePtr entry.heapRep entry.frameRep layout.lay ok.nh.1 ok.lawful
    layout.inSpan noWrap layout.live layout.sep
  have argRuns : Runs run bl (.seq (placeAddr place shape.locations) (.mov firstSlot (.slot RA))) frame heap
      (f₁.set firstSlot ((Operand.slot RA).eval f₁)) heap :=
    Runs.seq addrRuns (Runs.mov _ _ _ _ (by unfold FR at *; omega))
  have addrSlot : (f₁.set firstSlot ((Operand.slot RA).eval f₁)) firstSlot =
      UInt64.ofNat (placeA place shape.slotInfo env) := by
    rw [Frame.set_same, eval_slot, addr₁]
  have baseMid : (f₁.set firstSlot ((Operand.slot RA).eval f₁)) BP = UInt64.ofNat shape.frameBase := by
    rw [Frame.set_ne _ _ (by unfold BP RX at *; omega), base₁, entry.basePtr]
  -- the rest starts one slot on
  obtain ⟨frame', restExit⟩ := ih (f₁.set firstSlot ((Operand.slot RA).eval f₁)) (firstSlot + 1)
    { afterScratch := by dsimp only; omega, fits := by dsimp only; omega, basePtr := baseMid
      heapRep := entry.heapRep, frameRep := entry.frameRep.keep argRuns.keep
      argsOk := entry.argsOk.2 }
  have addrKept : frame' firstSlot = (f₁.set firstSlot ((Operand.slot RA).eval f₁)) firstSlot :=
    restExit.keepsBelow firstSlot (by dsimp only; omega) (by unfold RA RX at *; omega)
      (by unfold RX at *; omega)
  -- the place lies inside the frame, so its 8 bytes are in the span
  have inFrame := place_cov place ok.contig ok.lawful ok.ok entry.heapRep layout.lay ok.ext
    layout.live
  have h8 : Ty.u64.size = 8 := rfl
  simp only [eval_slot] at addrSlot addrKept
  refine ⟨frame', Runs.seq argRuns restExit.runs, fun y (hy : y < firstSlot) notRA notRX =>
    (restExit.keepsBelow y (by dsimp only; omega) notRA notRX).trans (by
      show (f₁.set firstSlot _) y = frame y
      rw [Frame.set_ne _ _ (by omega)]; exact keep₁ y notRA notRX), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [extArgs, extWords, EArgs.words] using restExit.words
  · simpa [extArgs, extBytes, EArgs.bytesIn] using restExit.bytesIn
  · simpa [extArgs, extCaps, EArgs.outCaps] using restExit.outCaps
  · simp only [extArgs, ExtAccIn, eval_slot, addrKept, addrSlot]
    refine ⟨?_, restExit.inSpan⟩
    exact acc_ofNat inFrame (by have := inFrame.le layout.sep; simp only [UInt64.size]; omega)
  · intro addrOp capOp isOut
    simp only [extArgs, extOutArg] at isOut
    simpa [EArgs.outAddr] using restExit.outAddr addrOp capOp isOut
  -- the second-word destination is this place, whose address is in `firstSlot`
  · intro hiOp isHi
    simp only [extArgs, extHiArg, Option.some.injEq] at isHi
    subst isHi
    exact ⟨_, rfl, by rw [eval_slot, addrKept, addrSlot]⟩

/-- Running the argument code of an extern call leaves the heap unchanged and builds exactly the
call record that the source call describes.

The code loads the words and the slices' addresses and lengths into slots from `call.firstSlot`.
The proof is by induction on the argument list, generalised over the first slot and the frame,
because each argument's code runs on the frame the previous ones left and the rest start further
along. Each kind of argument is one lemma, which runs this argument's code, takes the record of the
rest from the induction hypothesis and checks what this argument adds to it. -/
theorem extArgs_runs (run : RunSetting) {varTypes : List Ty} (shape : FrameShape)
    (call : ArgCall varTypes) (layout : FrameLayout bl varTypes shape)
    (entry : ExtArgsEntry shape call) :
    let out : ExtArgsOut := extArgs call.args shape.locations call.firstSlot
    ∃ frame' : Frame, ExtArgsExit run bl shape call out frame' := by
  -- Take the call apart, so that the induction can move its first slot and its frame. A field of
  -- `entry` or of the rest's exit then reads a variable through the call record, as in
  -- `{ …, firstSlot := firstSlot }.firstSlot`, and `omega` takes that for a new number. Such
  -- facts are restated with a type ascription, or with `dsimp only` before `omega`.
  obtain ⟨params, args, env, heap, frame, firstSlot⟩ := call
  induction args generalizing frame firstSlot with
  | nil =>
    -- No arguments: the code is `skip` and the record is empty.
    exact ⟨frame, Runs.skip _ _, fun _ _ _ _ => rfl, rfl, rfl, rfl, trivial, fun _ _ h => by
      simp [extArgs, extOutArg] at h, fun _ h => by simp [extArgs, extHiArg] at h⟩
  | word a rest ih => exact extArgs_word_runs run layout ih entry
  | bufIn buf rest ih =>
    cases buf with
    | const bs => exact extArgs_const_runs run layout ih entry
    | slice arr lo len => exact extArgs_slice_runs run layout ih entry
  | bufOut rest ih => exact extArgs_bufOut_runs run layout ih entry
  | sliceOut arr lo cap rest ih => exact extArgs_sliceOut_runs run layout ih entry
  | wordOut place rest ih => exact extArgs_wordOut_runs run layout ih entry

/-! ## The extern call

The theorems below add the extern call itself to the argument code. -/

/-- Without a mutable slice, the lowered arguments have no output buffer in memory. -/
theorem extArgs_noOut {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) (locs : List Loc)
    (h : args.noOut = true) : ∀ x, extOutArg (extArgs args locs x).record = none := by
  induction args with
  | nil => intro; rfl
  | word _ _ ih | bufOut _ ih => intro x; simpa [extArgs, extOutArg] using ih h _
  | bufIn b _ ih => cases b <;> intro x <;> simpa [extArgs, extOutArg] using ih h _
  | sliceOut | wordOut => simp [EArgs.noOut] at h

/-- Without a mutable slice or a second-word destination, the lowered arguments have no
second-word destination. -/
theorem extArgs_noHi {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) (locs : List Loc)
    (h : args.noOut = true) : ∀ x, extHiArg (extArgs args locs x).record = none := by
  induction args with
  | nil => intro; rfl
  | word _ _ ih | bufOut _ ih => intro x; simpa [extArgs, extHiArg] using ih h _
  | bufIn b _ ih => cases b <;> intro x <;> simpa [extArgs, extHiArg] using ih h _
  | sliceOut | wordOut => simp [EArgs.noOut] at h

/-- The extern's write into a mutable slice. The bytes `bs`, at most the capacity, written from the
address of element `lo` represent the environment where the array holds `vwrite` of them, and
nothing outside the array's storage changes. -/
theorem out_write_rel {varTypes : List Ty} {N : Nat} (a : Place varTypes (.arr .u8 N)) (lo cap : Atom varTypes .usize)
    {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat} {env : Env varTypes} {h : Heap}
    (hs : SliceOk locs S env a lo cap) (henv : MEnvRel h bp env locs S) (hl : Lay bp n varTypes locs S W)
    (hW : W.getD a.root false = true) (hb : bl.cur.base.toNat = bp) (hn : n ≤ bl.cur.size)
    (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) (bs : List UInt8)
    (hbs : bs.length ≤ (cap.denote env).toNat) :
    MEnvRel (wr h (placeA a S env + (lo.denote env).toNat) bs) bp
        (a.set env (vwrite (a.get env) (lo.denote env).toNat bs)) locs S ∧
      ∀ x, x < UInt64.size → ¬ InR (placeA a S env) N x →
        wr h (placeA a S env + (lo.denote env).toNat) bs (UInt64.ofNat x) = h (UInt64.ofNat x) := by
  have hg := place_get a hs.contig hs.lawful hs.ok henv hl hs.nh.2 hs.ext hs.ns
  rw [arr_u8_size] at hg
  have hfit := hs.fit
  have hrd := (bytes_repr_iff _ _).1 hg
  -- the array is in a live block, so it does not wrap
  have hcov := (place_cov a hs.contig hs.lawful hs.ok henv hl hs.ext hab).le hsep
  rw [arr_u8_size] at hcov
  replace hcov : placeA a S env + N ≤ UInt64.size := hcov
  have hout : ∀ x, x < UInt64.size → ¬ InR (placeA a S env) N x →
      wr h (placeA a S env + (lo.denote env).toNat) bs (UInt64.ofNat x) = h (UInt64.ofNat x) :=
    fun x hx hn => wr_other _ _ _ _ hx (by omega) (by unfold InR at hn; omega)
  refine ⟨place_set a hs.contig hs.lawful hs.ok henv hl hW hb hn hab hs.ext hs.ns _ _
    (fun x hx _ hn => hout x (hx.lt64 hsep) (by rwa [arr_u8_size] at hn)) ?_, hout⟩
  rw [arr_u8_size, bytes_repr_iff, vwrite_toList _ _ _ (by omega), ← hrd,
    rd_splice (o := (lo.denote env).toNat) (m := bs.length) (by omega) fun i hi hio =>
      wr_other _ _ _ _ (by omega) (by omega) (by omega), rd_wr _ _ _ (by omega)]

/-- With one U64 output place and no other output, the lowered arguments have no output buffer in
memory and have a second-word destination. -/
theorem extArgs_hi {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) (locs : List Loc)
    (h : args.hiOut = true) :
    ∀ x, extOutArg (extArgs args locs x).record = none ∧ ∃ o, extHiArg (extArgs args locs x).record = some o := by
  induction args with
  | nil | bufOut | sliceOut => simp [EArgs.hiOut] at h
  | word _ _ ih => intro x; simpa [extArgs, extOutArg, extHiArg] using ih h _
  | bufIn b _ ih => cases b <;> intro x <;> simpa [extArgs, extOutArg, extHiArg] using ih h _
  | wordOut _ as _ =>
    simp only [EArgs.hiOut, Bool.and_eq_true] at h
    intro x; exact ⟨by simpa [extArgs, extOutArg] using extArgs_noOut as locs h.1 _, _, rfl⟩

/-- With a mutable slice, the lowered arguments have an output buffer in memory. -/
theorem extArgs_out {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) (locs : List Loc)
    (h : args.oneOut = true) : ∀ x, ∃ o c, extOutArg (extArgs args locs x).record = some (o, c) := by
  induction args with
  | nil | bufOut | wordOut => simp [EArgs.oneOut] at h
  | word _ _ ih => intro x; simpa [extArgs, extOutArg] using ih h _
  | bufIn b _ ih => cases b <;> intro x <;> simpa [extArgs, extOutArg] using ih h _
  | sliceOut => intro x; exact ⟨_, _, rfl⟩

theorem _root_.Millipede.EArgs.noOut_of_oneOut {varTypes : List Ty} {ps : List ExtParam} (as : EArgs varTypes ps)
    (h : as.oneOut = true) : as.noOut = false := by
  induction as with
  | nil | bufOut => simp [EArgs.oneOut] at h
  | word _ _ ih | bufIn _ _ ih => exact ih h
  | sliceOut | wordOut => rfl

/-- The tick of an extern call costs what `exec` charges for the call. -/
theorem tick_ext_cost (costModel : CostModel) {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) :
    (Tick.ext args.depth args.slices).cost costModel = costModel.ext + args.cost costModel := by
  simp [Tick.cost, EArgs.cost, Nat.add_assoc]

/-- An extern call without an output buffer, with its word into slot `x`, loads the arguments into
`REXT…` and makes the call. The frame from `FR` on is unchanged except `x`, and the memory is
unchanged. -/
theorem ext_reach (run : RunSetting) {varTypes : List Ty} (sig : ExtSig) (args : EArgs varTypes sig.params)
    (hno : args.noOut = true) (hm : args.memOk = true) (hwc : args.wordCount ≤ FR - REXT)
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World} {tm : Tl}
    (H : MHyp run bl (.ext sig args) tm shape d env f h w cs)
    (x : Nat) (rest : Stmt) (K : List Kont) (c : Nat) :
    let result := Exp.exec run.oracle cs.sems run.costModel cs.costs .copy (.ext sig args) env w
    ∃ argFrame : Frame, argFrame BP = f BP ∧ (∀ y, FR ≤ y → argFrame y = f y) ∧
      ∀ bl' : Blocks, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent → ReachL run
        ⟨.seq (.tick (.ext args.depth args.slices)) (.seq (extArgs args shape.locations REXT).code
          (.seq (.ext sig.sym sig.noreturn x (extArgs args shape.locations REXT).record sig.flatC)
            rest)), K, f, h, w, c, bl'⟩
        ⟨.skip, .seq rest :: K, argFrame.set x result.val, h, result.world, c + result.steps, bl'⟩ := by
  -- every slice argument is one the lowering handles, by the term's own hypotheses
  have argsOk : args.MOk shape.locations shape.slotInfo env :=
    args.mOk_of (fun i H' h' => H.hole i H' h') H.lawful H.safe hm
      H.vs (fun i h => by simpa [Exp.VSafe] using h) fun i h => by
        simpa [Exp.noAddr] using (H.sl.na i h).1
  -- where the calling function's frame lies in memory
  have layout : FrameLayout bl varTypes shape := H.layout
  -- the argument code starts from the frame `f` and writes its words from slot `REXT`
  let call : ArgCall varTypes :=
    { params := sig.params, args, env, heap := h, frame := f, firstSlot := REXT }
  have entry : ExtArgsEntry shape call :=
    { afterScratch := show RX < REXT by decide
      fits := show REXT + args.wordCount ≤ FR by simp only [REXT, FR] at hwc ⊢; omega
      basePtr := H.bpOk, heapRep := H.envRel, frameRep := H.sl.rel, argsOk := argsOk }
  -- run the argument code; it leaves the frame `argFrame` and builds the record
  obtain ⟨argFrame, argsRan⟩ := extArgs_runs run shape call layout entry
  -- the record's words, input bytes and capacities make up the Core call; `argsRan` states them
  -- for `call`'s fields, which `rw` matches with `args` and `env` and `simp` does not
  have recordIsCall : (⟨sig.sym, extWords argFrame (extArgs args shape.locations REXT).record,
      extBytes h argFrame (extArgs args shape.locations REXT).record,
      extCaps argFrame (extArgs args shape.locations REXT).record⟩ : Call) = sig.call args env := by
    rw [argsRan.words, argsRan.bytesIn, argsRan.outCaps]; rfl
  -- the frame base is below `REXT` and the variables' slots from `FR` on, so both are kept
  refine ⟨argFrame, argsRan.keepsBelow BP (show BP < REXT by decide) (by decide) (by decide),
    argsRan.runs.keep, fun bl' hc hs hln => ?_⟩
  -- the machine steps through the tick, the argument code and the extern call
  simp only [Exp.exec]
  refine ReachL.step' H.notHalted (by simp only [exec1]; exact ReachL.step' H.notHalted (by
    simp only [exec1]; exact ReachL.step' H.notHalted (by
    simp only [exec1, tick_ext_cost]; exact ReachL.step' H.notHalted (by
    simp only [exec1]; exact (argsRan.runs.run bl' hc hs hln _ w _ H.notHalted).trans (ReachL.step' H.notHalted (by
    simp only [exec1]; exact ReachL.step' H.notHalted (by
    simp only [exec1]; exact ReachL.step' H.notHalted (by
    simp only [exec1, extRun_none (extArgs_noOut args shape.locations hno REXT)
      (extArgs_noHi args shape.locations hno REXT)]; rw [recordIsCall]
    exact ReachL.refl _) (ExtAccIn.congr hc hs hln _ argsRan.inSpan))))))))

/-- The case of an extern call without an output buffer, whose word goes through `RX` to the
destination. -/
theorem msound_ext {varTypes : List Ty} (sig : ExtSig) (args : EArgs varTypes sig.params)
    (hno : args.noOut = true) (hm : args.memOk = true) (hwc : args.wordCount ≤ FR - REXT) :
    MSoundAt run (.ext sig args) cs := by
  refine .leafW (fun shape d env k f h w c bl H => ?_) fun K shape d env k f h w c bl H => ?_
  rotate_left
  -- tail mode `word K`: the result word goes straight to slot `K`
  · intro bl' hc hs hln
    obtain ⟨f₁, hf₁, hk₁, hreach⟩ := ext_reach run sig args hno hm hwc H K .skip k c
    simp only [lowerM]
    generalize Exp.exec run.oracle cs.sems run.costModel cs.costs .copy (.ext sig args) env w = r at hreach ⊢
    cases hh : r.world.halted with
    | true =>
      exact (hreach bl' hc hs hln).mono fun _ e => e ▸ ⟨rfl, Nat.le_refl _, Or.inl hh⟩
    | false =>
      have hK := H.tmOk.1
      refine ((hreach bl' hc hs hln).trans (ReachL.step' hh (by simp only [exec1]; exact ReachL.refl _))).mono ?_
      rintro _ rfl
      refine ⟨rfl, Nat.le_refl _, Or.inr ⟨rfl, rfl, rfl, ?_, ?_, fun _ _ _ => rfl, fun x hx hp => ?_, hc, hs, hln⟩⟩
      · simp only; rw [Frame.set_ne _ _ (by simp only [FR, BP] at hK ⊢; omega)]; exact hf₁
      · exact (wordsRel_one (by decide)).2 (by show WordRel _ _ ((f₁.set K r.val) K); rw [Frame.set_same]; exact wordRel_u64 _)
      · simp only; rw [Frame.set_ne _ _ (Nat.ne_of_lt (SProt.lt_word H.tmOk hp))]; exact hk₁ x hx
  -- tail mode `none`: the result word goes through `RX` and is stored at the destination
  have hdn := H.dn0; have hd := H.away0; have hb := H.noWrap; have hbL := H.inSpan
  intro bl' hc hs hln
  obtain ⟨f₁, hf₁, hk₁, hreach⟩ := ext_reach run sig args hno hm hwc H RX
    (.store .w64 (.slot BP) (UInt64.ofNat d) (.slot RX)) k c
  have hf₁' : f₁ BP = UInt64.ofNat shape.frameBase := hf₁.trans H.bpOk
  generalize Exp.exec run.oracle cs.sems run.costModel cs.costs .copy (.ext sig args) env w = r at hreach ⊢
  cases hh : r.world.halted with
  | true =>
    exact (hreach bl' hc hs hln).mono fun _ e => e ▸ ⟨rfl, Nat.le_refl _, Or.inl hh⟩
  | false =>
    obtain ⟨B, hBl, hBr, hBs⟩ := storeOk_u64 r.val h (shape.frameBase + d)
    rw [show scalarWidth Ty.u64.size = .w64 by decide] at hBs
    refine ((hreach bl' hc hs hln).trans (ReachL.step' hh (by
      simp only [exec1]; exact ReachL.step' hh (by
        simp only [exec1, eval_slot, Frame.set, ↓reduceIte, show (BP = RX) = False by decide,
          hf₁', ofNat_add_ofNat, hBs]; exact ReachL.refl _) (by
        show bl'.Covers ((Operand.slot BP).eval (f₁.set RX r.val) + UInt64.ofNat d).toNat
          (((Operand.slot BP).eval (f₁.set RX r.val) + UInt64.ofNat d).toNat + Width.bytes .w64)
        rw [eval_slot, Frame.set_ne _ _ (by decide), hf₁', ofNat_add_ofNat]
        exact acc_ofNat ((hbL.mono (by omega) (by simp only [Width.bytes]; have : Ty.u64.size = 8 := rfl; omega)).congr hc hs hln)
          (by have : Ty.u64.size = 8 := rfl; omega))))).mono ?_
    rintro _ rfl
    refine ⟨rfl, Nat.le_refl _,
      Or.inr ⟨rfl, rfl, rfl, by simp [Frame.set, hf₁', H.bpOk], ?_, ?_,
        fun x hx _ => (Frame.set_keep f₁ _ (by decide) x hx).trans (hk₁ x hx), hc, hs, hln⟩⟩
    · show Data.reprBytes _ (rd _ _ Ty.u64.size)
      rw [← hBl, rd_wr _ _ _ (by omega)]; exact hBr
    · intro x hx hl; unfold Prot InR at hx
      exact wr_out (by omega) (hl.lt64 H.sep) (by omega)

/-- What the outputs of an `extMut` call do when the oracle replies `q`. The machine's extern call
returns the reply's word and leaves the heap `heapAfter`, Core's arguments take the reply to the
environment `envAfter`, the heap represents that environment, memory outside the writable roots is
unchanged, and the frame slots still represent the slot-resident variables. This is proof-only
evidence. -/
structure ExtMutEffect (run : RunSetting) {varTypes : List Ty} (sig : ExtSig) (args : EArgs varTypes sig.params)
    (shape : FrameShape) (env : Env varTypes) (heap : Heap) (argFrame : Frame) (w : World)
    (q : Reply × World) (heapAfter : Heap) (envAfter : Env varTypes) : Prop where
  /-- the machine's extern call returns the reply's word and leaves `heapAfter` -/
  machine : extRun run.oracle sig.sym sig.noreturn (extArgs args shape.locations REXT).record argFrame heap w =
    (q.1.result, heapAfter, q.2)
  /-- Core's arguments take the reply's outputs to `envAfter` -/
  fill : args.fill env env (fitOut (sig.call args env).outCaps q.1.bytesOut) q.1.result2 = envAfter
  /-- the heap after the call represents `envAfter` -/
  memRel : MEnvRel heapAfter shape.frameBase envAfter shape.locations shape.slotInfo
  /-- memory outside the writable roots' storage is unchanged -/
  outside : ∀ x, x < UInt64.size → ¬ InW varTypes shape.slotInfo shape.writable x →
    heapAfter (UInt64.ofNat x) = heap (UInt64.ofNat x)
  /-- the frame slots still represent the slot-resident variables -/
  frameRel : ∀ fr : Frame, FEnvRel fr env shape.locations shape.slotInfo →
    FEnvRel fr envAfter shape.locations shape.slotInfo

/-- An extern call whose outputs write memory, `let x := sig(args); k`, refines Core when its
outputs have an `ExtMutEffect` for every reply. The machine loads the arguments, makes the call,
which leaves the heap of the effect, and stores the result word as the continuation's variable,
in its slot or in the frame. The two output kinds, a mutable slice and a C function's second result
word, each supply the effect. -/
theorem msound_extOut {varTypes : List Ty} {u : Ty} (sig : ExtSig) (args : EArgs varTypes sig.params)
    (k : Exp fnSigs (.u64 :: varTypes) u) (hm : args.memOk = true) (hwc : args.wordCount ≤ FR - REXT)
    (ih : MSoundAt run k cs)
    (effect : ∀ tm shape d env f h w bl, MHyp run bl (.extMut sig args k) tm shape d env f h w cs →
      args.MOk shape.locations shape.slotInfo env → ∀ argFrame,
      ExtArgsExit run bl shape ⟨sig.params, args, env, h, f, REXT⟩ (extArgs args shape.locations REXT) argFrame →
      ∃ heapAfter envAfter, ExtMutEffect run sig args shape env h argFrame w
        (w.ask run.oracle (sig.call args env) sig.noreturn) heapAfter envAfter) :
    MSoundAt run (.extMut sig args k) cs := by
  refine fun tm shape d env kk f h w c bl H => ?_
  have hb := H.size; have hbL := H.room; have hab := H.live
  simp only [Exp.ownData] at hb hbL
  have A : ArmOk (.extMut sig args k) k tm shape.writable :=
    { conf := by cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using H.conf,
      restr := H.restr.2, lawful := H.lawful.2, frozen := H.frozen, avoids := fun _ _ h => h.2 }
  obtain ⟨hok, hsk⟩ := H.safe
  -- every slice argument is one the lowering handles, by the term's own hypotheses
  have argsOk : args.MOk shape.locations shape.slotInfo env :=
    args.mOk_of (fun i H' h' => (H.hole i H' h').1) H.lawful.1 hok hm H.vs
      (fun i h => by simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1) fun i h => by
        have := (H.sl.na i h).1; simp only [Exp.noAddr, Bool.and_eq_true] at this; exact this.1
  -- where the calling function's frame lies in memory
  have layout : FrameLayout bl varTypes shape := H.layout
  -- the argument code starts from the frame `f` and writes its words from slot `REXT`
  let call : ArgCall varTypes :=
    { params := sig.params, args, env, heap := h, frame := f, firstSlot := REXT }
  have entry : ExtArgsEntry shape call :=
    { afterScratch := show RX < REXT by decide
      fits := show REXT + args.wordCount ≤ FR by simp only [REXT, FR] at hwc ⊢; omega
      basePtr := H.bpOk, heapRep := H.envRel, frameRep := H.sl.rel, argsOk := argsOk }
  -- run the argument code; it leaves the frame `argFrame` and builds the record
  obtain ⟨argFrame, argsRan⟩ := extArgs_runs run shape call layout entry
  have argBase : argFrame BP = UInt64.ofNat shape.frameBase :=
    (argsRan.keepsBelow BP (show BP < REXT by decide) (by decide) (by decide)).trans H.bpOk
  -- the record's words, input bytes and capacities make up the Core call; `argsRan` states them
  -- for `call`'s fields, which `rw` matches with `args` and `env` and `simp` does not
  have recordIsCall : (⟨sig.sym, extWords argFrame (extArgs args shape.locations REXT).record,
      extBytes h argFrame (extArgs args shape.locations REXT).record,
      extCaps argFrame (extArgs args shape.locations REXT).record⟩ : Call) = sig.call args env := by
    rw [argsRan.words, argsRan.bytesIn, argsRan.outCaps]; rfl
  -- what the call's output does to the heap and the environment, for the oracle's reply `q`
  obtain ⟨heapAfter, envAfter, eff⟩ := effect tm shape d env f h w bl H argsOk argFrame argsRan
  generalize hq : w.ask run.oracle (sig.call args env) sig.noreturn = q at eff
  -- the call, from the tick to the state after the extern, with its word in slot `x`
  have hreach : ∀ (bl' : Blocks), bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent → ∀ (x : Nat) (rest : Stmt), ReachL run ⟨.seq (.tick (.ext args.depth args.slices))
        (.seq (extArgs args shape.locations REXT).code (.seq (.ext sig.sym sig.noreturn x (extArgs args shape.locations REXT).record sig.flatC)
          rest)), kk, f, h, w, c, bl'⟩
      ⟨.skip, .seq rest :: kk, argFrame.set x q.1.result, heapAfter,
        q.2, c + (run.costModel.ext + args.cost run.costModel), bl'⟩ := by
    intro bl' hc hs hln x rest
    refine ReachL.step' H.notHalted (by simp only [exec1]; exact ReachL.step' H.notHalted (by
      simp only [exec1]; exact ReachL.step' H.notHalted (by
      simp only [exec1, tick_ext_cost]; exact ReachL.step' H.notHalted (by
      simp only [exec1]; exact (argsRan.runs.run bl' hc hs hln _ w _ H.notHalted).trans (ReachL.step' H.notHalted (by
      simp only [exec1]; exact ReachL.step' H.notHalted (by
      simp only [exec1]; exact ReachL.step' H.notHalted (by
      simp only [exec1]; rw [eff.machine]; exact ReachL.refl _) (ExtAccIn.congr hc hs hln _ argsRan.inSpan))))))))
  rw [hq, eff.fill] at hsk
  have hexec : Exp.exec run.oracle cs.sems run.costModel cs.costs tm.hb (.extMut sig args k) env w =
      ⟨(k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons q.1.result (envAfter)) q.2).val,
       (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons q.1.result (envAfter)) q.2).world,
       run.costModel.ext + args.cost run.costModel +
        (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons q.1.result (envAfter)) q.2).steps⟩ := by
    simp only [Exp.exec, hq, eff.fill, Tl.hb_up]
  rw [hexec]
  -- memory that the call may change lies in a writable root, so it is not protected
  have hprot : ∀ x, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable x →
      ¬ InW varTypes shape.slotInfo shape.writable x := fun _ hx => hx.2.2
  simp only [lowerM]
  cases hh : q.2.halted with
  | true =>
    split <;>
    · refine fun bl' hc hs hln => (hreach bl' hc hs hln _ _).mono fun _ e => e ▸
        ⟨(exec_halted run.oracle run.costModel k _ _ hh cs.halts).symm, by simp only; omega, Or.inl ?_⟩
      rw [exec_halted run.oracle run.costModel k _ _ hh cs.halts]; exact hh
  | false =>
  have hfk₁ : ∀ x, FR ≤ x → argFrame x = f x := argsRan.runs.keep
  split
  · -- a slot-resident result: the extern's word straight into the binder's slot
    rename_i hsb
    simp only [Exp.slotBind, Bool.and_eq_true] at hsb
    have h8 : Ty.u64.size = 8 := rfl
    have hfK : (argFrame.set (FR + slotsIn shape.locations) q.1.result) BP = UInt64.ofNat shape.frameBase := by
      rw [Frame.set_slot_BP, argBase]
    have hK := ih.app (H.pushSlot A q.1.result (Nat.le_refl _) (by omega) hfK eff.memRel
      ((eff.frameRel _ (H.sl.rel.keep hfk₁)).below H.sl.ok fun x _ hx =>
        Frame.set_ne _ _ (by omega)) rfl
      ((wordsRel_one (by decide)).2 (by rw [Frame.set_same]; exact wordRel_u64 _)) hsk hh hsb.1.2) kk
      (c + (run.costModel.ext + args.cost run.costModel))
    refine (MSimAt.preK (.unpush (Nat.le_refl _) (by omega) hK)
      (fun bl' hc hs hln => (hreach bl' hc hs hln _ _).trans (ReachL.step' hh (by simp only [exec1]; exact ReachL.refl _)))
      rfl (hfK.trans H.bpOk.symm) (fun x hx hl => eff.outside x (hl.lt64 H.sep) (hprot x hx))
      (fun x hx hp => by
        show (argFrame.set _ _) x = f x
        rw [Frame.set_ne _ _ (by have := SProt.lt H.sl.ok hp; omega)]; exact hfk₁ x hx)).of_eq rfl rfl rfl
  · have h8 : Ty.u64.size = 8 := rfl
    obtain ⟨B, hBl, hBr, hBs⟩ := storeOk_u64 q.1.result (heapAfter)
      (shape.frameBase + shape.frameBytes)
    rw [show scalarWidth Ty.u64.size = .w64 by decide] at hBs
    have hf₂ : (argFrame.set RX q.1.result) BP = UInt64.ofNat shape.frameBase := by
      rw [Frame.set_ne _ _ (by decide), argBase]
    have hv : Data.reprBytes q.1.result
        (rd (wr (heapAfter) (shape.frameBase + shape.frameBytes) B) (shape.frameBase + shape.frameBytes) Ty.u64.size) := by
      rw [← hBl, rd_wr _ _ _ (by have : Ty.u64.size = 8 := rfl; omega)]; exact hBr
    have hfk₂ : ∀ x, FR ≤ x → (argFrame.set RX q.1.result) x = f x := fun x hx =>
      (Frame.set_keep argFrame _ (by decide) x hx).trans (argsRan.runs.keep x hx)
    have hK := ih.app (H.push A q.1.result (Nat.le_refl _) (by omega) hf₂
      (eff.memRel.above H.layout fun y hl hy => wr_out (by have : Ty.u64.size = 8 := rfl; omega)
        (hl.lt64 H.sep) (by have : Ty.u64.size = 8 := rfl; omega))
      (eff.frameRel _ (H.sl.rel.keep hfk₂)) hv hsk hh) kk
      (c + (run.costModel.ext + args.cost run.costModel))
    have hreach₂ : ∀ bl' : Blocks, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent → ReachL run ⟨.skip, .seq (.seq (.store .w64 (.slot BP) (UInt64.ofNat shape.frameBytes) (.slot RX))
          (lowerM k tm.up ⟨.own shape.frameBytes :: shape.locations, shape.frameBytes + 8, d⟩ cs.targets)) :: kk,
        argFrame.set RX q.1.result, heapAfter, q.2,
        c + (run.costModel.ext + args.cost run.costModel), bl'⟩
        ⟨lowerM k tm.up ⟨.own shape.frameBytes :: shape.locations, shape.frameBytes + 8, d⟩ cs.targets, kk, argFrame.set RX q.1.result,
          wr (heapAfter) (shape.frameBase + shape.frameBytes) B, q.2,
          c + (run.costModel.ext + args.cost run.costModel), bl'⟩ := fun bl' hc hs hln =>
      ReachL.step' hh (by simp only [exec1]; exact ReachL.step' hh (by
        simp only [exec1]; exact ReachL.step' hh (by
        simp only [exec1, eval_slot, hf₂, ofNat_add_ofNat, Frame.set_same, hBs]
        exact ReachL.step' hh (by simp only [exec1]; exact ReachL.refl _)) (by
          show bl'.Covers
            ((Operand.slot BP).eval (argFrame.set RX q.1.result) +
              UInt64.ofNat shape.frameBytes).toNat
            (((Operand.slot BP).eval (argFrame.set RX q.1.result) +
              UInt64.ofNat shape.frameBytes).toNat + Width.bytes .w64)
          rw [eval_slot, hf₂, ofNat_add_ofNat]
          exact acc_ofNat (((H.cov (m := shape.frameBytes + 8) (by omega)).1.congr hc hs hln).mono
            (by omega) (by simp only [Width.bytes]; omega)) (by omega))))
    refine (MSimAt.preK (.unpush (Nat.le_refl _) (by omega) hK)
      (fun bl' hc hs hln => (hreach bl' hc hs hln _ _).trans (hreach₂ bl' hc hs hln)) rfl
      (hf₂.trans H.bpOk.symm) (fun x hx hl => ?_) (fun x hx _ => hfk₂ x hx)).of_eq rfl rfl rfl
    simp only [FrameShape.pushOwn] at hx; have hx1 := hx.1; have hxl := hl.lt64 H.sep
    show wr heapAfter (shape.frameBase + shape.frameBytes) B (UInt64.ofNat x) = h (UInt64.ofNat x)
    rw [wr_out (by have : Ty.u64.size = 8 := rfl; omega) (by omega) (by omega),
      eff.outside x (by omega) (hprot x hx)]


/-- The case of an extern call writing a mutable slice, as in `read(fd, &mut a[lo..lo+cap])`. The
machine writes at most `cap` bytes of the reply from the address of element `lo`, which represents
the array written with `vwrite`, and the result word is stored as the continuation's variable. -/
theorem msound_extMut {varTypes : List Ty} {u : Ty} (sig : ExtSig) (args : EArgs varTypes sig.params)
    (k : Exp fnSigs (.u64 :: varTypes) u) (h1 : args.oneOut = true) (hm : args.memOk = true)
    (hwc : args.wordCount ≤ FR - REXT)
    (ih : MSoundAt run k cs) : MSoundAt run (.extMut sig args k) cs := by
  refine msound_extOut sig args k hm hwc ih fun tm shape d env f h w bl H argsOk argFrame argsRan => ?_
  have hb := H.size; have hbL := H.room
  simp only [Exp.ownData] at hb hbL
  -- the one mutable slice `a[lo..lo+cap]`: its address, capacity and what writing it does
  obtain ⟨N, a, lo, cap, hs, hW, hoa, hcaps, hfill⟩ := args.oneOut_spec h1 argsOk H.restr.1
  -- the record has an output buffer, and its address operand evaluates to the slice's address
  obtain ⟨addrOp, capOp, isOut⟩ := extArgs_out args shape.locations h1 REXT
  obtain ⟨addr, addrFound, addrIsSlice⟩ := argsRan.outAddr addrOp capOp isOut
  obtain rfl := Option.some.inj (addrFound.symm.trans hoa)
  have recordIsCall : (⟨sig.sym, extWords argFrame (extArgs args shape.locations REXT).record,
      extBytes h argFrame (extArgs args shape.locations REXT).record,
      extCaps argFrame (extArgs args shape.locations REXT).record⟩ : Call) = sig.call args env := by
    rw [argsRan.words, argsRan.bytesIn, argsRan.outCaps]; rfl
  -- the oracle's reply `q`, and the bytes `bs` of it that fit the slice
  generalize hq : w.ask run.oracle (sig.call args env) sig.noreturn = q
  generalize hbs' : (fitOut (sig.call args env).outCaps q.1.bytesOut).headD [] = bs
  have hbsl : bs.length ≤ (cap.denote env).toNat := by
    rw [← hbs']; simp only [ExtSig.call, hcaps]; exact fitOut_one_le _ _
  obtain ⟨henv₁, hout₁⟩ := out_write_rel a lo cap hs H.envRel H.lay hW H.base (by omega) H.live H.sep bs hbsl
  refine ⟨_, _, ⟨?_, by rw [hfill, hbs'], henv₁, fun x hx hn => hout₁ x hx fun hin =>
    hn (InW.place a hW (place_in a hs.contig hs.lawful hs.ok H.envRel H.lay hs.ext
      (by rwa [arr_u8_size])) H.lay.length.2), fun fr hr => hr.place_set a hs.ns _⟩⟩
  -- the extern returns the reply's word and writes `bs` from the slice's address
  rw [← hbs']; simp only [extRun, isOut, addrIsSlice, writeBytes_eq_wr]
  rw [recordIsCall, hq, argsRan.outCaps]; rfl

/-- The case of a C function's call with a second result word, as in `let x := f(a, &mut hi)`. The
machine stores the reply's second word at the address of the U64 place, which represents the
environment with the place set to it, and the result word is stored as the continuation's
variable. -/
theorem msound_extHi {varTypes : List Ty} {u : Ty} (sig : ExtSig) (args : EArgs varTypes sig.params)
    (k : Exp fnSigs (.u64 :: varTypes) u) (h1 : args.hiOut = true) (hm : args.memOk = true)
    (hwc : args.wordCount ≤ FR - REXT)
    (ih : MSoundAt run k cs) : MSoundAt run (.extMut sig args k) cs := by
  refine msound_extOut sig args k hm hwc ih fun tm shape d env f h w bl H argsOk argFrame argsRan => ?_
  have hb := H.size; have hbL := H.room
  simp only [Exp.ownData] at hb hbL
  have h8 : Ty.u64.size = 8 := rfl
  -- the U64 place `p`: its address and what setting it does
  obtain ⟨p, ok, hW, hia, hcaps, hfill⟩ := args.hiOut_spec h1 argsOk H.restr.1
  -- the record has no output buffer, and its second-word destination is the place's address
  obtain ⟨noOut, hiOp, isHi⟩ := extArgs_hi args shape.locations h1 REXT
  obtain ⟨addr, addrFound, addrIs⟩ := argsRan.hiAddr hiOp isHi
  obtain rfl := Option.some.inj (addrFound.symm.trans hia)
  have recordIsCall : (⟨sig.sym, extWords argFrame (extArgs args shape.locations REXT).record,
      extBytes h argFrame (extArgs args shape.locations REXT).record,
      extCaps argFrame (extArgs args shape.locations REXT).record⟩ : Call) = sig.call args env := by
    rw [argsRan.words, argsRan.bytesIn, argsRan.outCaps]; rfl
  -- the place lies in the frame, and the word's 8 bytes `B` are stored there
  have inFrame := (place_cov p ok.contig ok.lawful ok.ok H.envRel H.lay ok.ext H.live).le H.sep
  replace inFrame : placeA p shape.slotInfo env + Ty.u64.size ≤ UInt64.size := inFrame
  generalize hq : w.ask run.oracle (sig.call args env) sig.noreturn = q
  obtain ⟨B, hBl, hBr, hBs⟩ := storeOk_u64 q.1.result2 h (placeA p shape.slotInfo env)
  rw [show scalarWidth Ty.u64.size = .w64 by decide] at hBs
  refine ⟨wr h (placeA p shape.slotInfo env) B, p.set env q.1.result2, ⟨?_, by rw [hfill],
    place_set p ok.contig ok.lawful ok.ok H.envRel H.lay hW H.base (by omega) H.live ok.ext ok.ns _ _
      (fun x hx _ hn => wr_other _ _ _ _ (hx.lt64 H.sep) (by omega) (by unfold InR at hn; omega))
      (by rw [← hBl, rd_wr _ _ _ (by omega)]; exact hBr),
    fun x hx hn => wr_other _ _ _ _ hx (by omega) ((Nat.lt_or_ge x (placeA p shape.slotInfo env)).elim
      Or.inl fun hge => Or.inr (Nat.le_of_not_lt fun hlt => hn (InW.place p hW (place_in p ok.contig ok.lawful ok.ok H.envRel H.lay ok.ext
        (show InR (placeA p shape.slotInfo env) Ty.u64.size x by unfold InR; omega)) H.lay.length.2))),
    fun fr hr => hr.place_set p ok.ns _⟩⟩
  -- the extern returns the reply's word and stores its second word at the place's address
  simp only [extRun, noOut, isHi, addrIs]
  rw [recordIsCall, hq, hBs]

end Millipede.Flat
