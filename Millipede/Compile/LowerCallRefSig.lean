module

public import Millipede.Compile.LowerSigSim
public import Millipede.Compile.LowerCallRef

@[expose] public section

/-!
# The contract of a call with reference arguments by signature

A module calls a function of another module with reference arguments knowing only its signature.
The call passes each argument in one word, as the callee's convention says: an owned word argument
by value, any other owned argument as the address of a copy that the caller makes at its watermark,
and a reference argument as the address of its place. A slice parameter is preceded by an owned
word parameter, its length, so a shared slice crosses the call as the address of its first cell and
its length word, and the callee reads, or for a `&mut` slice writes, as many cells as the length
word says (`Ty.lenBytes`). A view `p[lo..lo+len]` is passed with the length argument `len` itself
(`RArgs.lensOk`), so these cells are the view's. The callee writes each `&mut` referent in place and
keeps the cells of a `&mut` slice below its length full, so the slice keeps the length it was passed and
nothing is copied back after the call. An open run runs the call in one step as the callee's hook,
and sees the same callee as for a call by signature with the declared result (`importCallee`).

`RefSigHookSound` is the contract of such a hook. From every entry whose argument words and memory
hold an environment of the callee's parameters (`ArgsHold`) that meets the callee's precondition,
and whose writable ranges (`refLent`, the copies, the `&mut` referents and the result's bytes) share
no byte with each other or with the shared referents, the hook leaves the world of the callee's
meaning, costs at most its charge, keeps every byte outside the writable ranges, returns the
declared result as a call by signature does (`SigRetAt`), and leaves each `&mut` parameter's final
value at its referent with the cells of a slice below its length full (`RModes.FinalAt`).

`CallRefSigOk` says that a run hooks the callee of a member of the callee signatures with such a
hook, and `LowerCallRefSig.Statement` says that the lowered call then simulates the Core call.

Theorem map:
- `lowerCallRefSig_sound` proves `LowerCallRefSig.Statement`. The argument passing is the one of a
  call with a body (`callRefArgs_pass`, Millipede/Compile/LowerCallRef.lean). The memory lowering
  passes no whole view by signature, and passes each view after its own length atom, so every argument place is live and holds the bytes its callee reads (`RArgs.refsLive_of`,
  with `Place.lenBytes_le_sz` and `Atom.num_of_lenKey`), and its bytes represent the argument over
  its type's layout (`Place.arg_repr`).
- `RArgs.argsHold_of` gives the hook's entry, and `RArgs.lent_ranges`, which uses
  `RArgs.refsApart_ranges`, with `LentFacts.refLent` shows the lent ranges apart and every
  protected byte outside them.
- `RArgs.final_compAt` turns the hook's final values into the in-place components that the
  write-back reads (`callRef_writeBack`), `RArgs.backOk_of_final` with `Place.backOk_of_keep` gives
  the write-back condition of each `&mut` slice from its full cells, and `callRef_word_cont`
  or `callRef_cont` runs the continuation.
- `lowerM_sound` and `lowerM_soundR` (Millipede/Compile/LowerSound.lean) use
  `lowerCallRefSig_sound` at each call with reference arguments by signature.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig}

/-- The bytes of a shared referent of type `t` that its callee reads, when the length parameter
before it holds `len`: the first `len` cells of a value laid out as cells, such as a slice view, but
never more than `t`'s bytes, and all of `t`'s bytes of any other value. -/
def _root_.Millipede.Ty.lenBytes (t : Ty) (len : Nat) : Nat :=
  match t.data.shape with
  | .slots _ sh => min t.size (sh.size * len)
  | _ => t.size

/-- The number that the bytes of value `v` of type `t` denote, which for the length parameter of a
slice is the length. -/
def _root_.Millipede.Ty.num (t : Ty) (v : t.carrier) : Nat := natOfBytes (Data.encodeBytes v)

/-- The first value of an environment. -/
def _root_.Millipede.Env.head {t : Ty} {ps : List Ty} : Env (t :: ps) → t.carrier
  | .cons v _ => v

/-- An environment without its first value. -/
def _root_.Millipede.Env.tail {t : Ty} {ps : List Ty} : Env (t :: ps) → Env ps
  | .cons _ env => env

@[simp] theorem _root_.Millipede.Env.head_cons {t : Ty} {ps : List Ty} (v : t.carrier) (env : Env ps) :
    (Env.cons v env).head = v := rfl
@[simp] theorem _root_.Millipede.Env.tail_cons {t : Ty} {ps : List Ty} (v : t.carrier) (env : Env ps) :
    (Env.cons v env).tail = env := rfl

/-- The ranges that the parameters of modes `modes` from number `j`, with values `penv` and argument
words `ws`, lend their callee to write, each as an address and a size: the copy of each owned
parameter that `wp` does not mark as a word, and the bytes of each `&mut` referent that its callee
writes (`Ty.lenBytes`), which for a slice are as many cells as the value of its length parameter,
the owned parameter before it, says, and `len` for the first parameter. -/
def _root_.Millipede.RModes.mutRanges (wp : Nat → Bool) :
    {ps os : List Ty} → RModes ps os → Env ps → List UInt64 → Nat → Nat → List (Nat × Nat)
  | _, _, .own (t := t) m, env, w :: ws, j, _ =>
    (if wp j then [] else [(w.toNat, t.size)]) ++ m.mutRanges wp env.tail ws (j + 1) (t.num env.head)
  | _, _, .shr m, env, _ :: ws, j, _ => m.mutRanges wp env.tail ws (j + 1) 0
  | _, _, .mut (t := t) m, env, w :: ws, j, len =>
    (w.toNat, t.lenBytes len) :: m.mutRanges wp env.tail ws (j + 1) 0
  | _, _, _, _, _, _, _ => []

/-- The referents of the shared reference parameters of modes `modes`, with values `penv` and
argument words `ws`, each as an address and the bytes the callee reads (`Ty.lenBytes`): a slice's
first cells, as many as the value of its length parameter, the owned parameter before it, says, and
`len` for the first parameter. The callee reads them and does not write them. -/
def _root_.Millipede.RModes.shrRanges :
    {ps os : List Ty} → RModes ps os → Env ps → List UInt64 → Nat → List (Nat × Nat)
  | _, _, .own (t := t) m, env, _ :: ws, _ => m.shrRanges env.tail ws (t.num env.head)
  | _, _, .shr (t := t) m, env, w :: ws, len => (w.toNat, t.lenBytes len) :: m.shrRanges env.tail ws 0
  | _, _, .mut m, env, _ :: ws, _ => m.shrRanges env.tail ws 0
  | _, _, _, _, _, _ => []

/-- The memory `h` holds the final values `outs` of the `&mut` parameters of modes `modes` at the
referents whose addresses are their argument words `ws`, and the final value of a slice has full
the cells below its length, which the length parameter before it holds and `len` before the first
parameter, so the slice comes back with the length it was passed. -/
def _root_.Millipede.RModes.FinalAt (h : Heap) :
    {ps os : List Ty} → RModes ps os → Env ps → (Ty.tup os).carrier → List UInt64 → Nat → Prop
  | _, _, .nil, _, _, _, _ => True
  | _, _, .own (t := t) m, env, outs, _ :: ws, _ => m.FinalAt h env.tail outs ws (t.num env.head)
  | _, _, .shr m, env, outs, _ :: ws, _ => m.FinalAt h env.tail outs ws 0
  | _, _, .mut (t := t) m, env, outs, w :: ws, len =>
    Data.reprBytes outs.1 (rd h w.toNat t.size) ∧
      (ParamKind.ofRef t true = .slice true → OccsFull len (Data.occs outs.1)) ∧
      m.FinalAt h env.tail outs.2 ws 0
  | _, _, _, _, _, _, _ => False

/-- The ranges that a call with reference arguments of convention `c` and modes `modes` lends its
callee to write: the result's bytes at `rp` when the result comes back through memory, and the
writable ranges of the parameters (`RModes.mutRanges`). -/
def refLent (c : SigConv) {ps os : List Ty} (modes : RModes ps os) (r : Ty) (penv : Env ps)
    (ws : List UInt64) (rp : UInt64) : List (Nat × Nat) :=
  (if c.retPtr then [(rp.toNat, r.size)] else []) ++ modes.mutRanges c.wordParam penv ws 0 0

/-- The ranges `x` and `y`, each an address and a size, share no byte. -/
def RangeApart (x y : Nat × Nat) : Prop := ∀ a, InR x.1 x.2 a → ¬ InR y.1 y.2 a

/-- The writable ranges `lent` share no byte with each other or with a read-only range `shared`,
and no range runs past the top of the address space. Read-only ranges may overlap each other. -/
def RefRangesApart (lent shared : List (Nat × Nat)) : Prop :=
  lent.Pairwise RangeApart ∧ (∀ x ∈ lent, ∀ y ∈ shared, RangeApart x y) ∧
    ∀ x ∈ lent ++ shared, x.1 + x.2 ≤ 2 ^ 64

/-- What the hook `hk` gives back from the argument words `vs`, memory `h` and world `w` of a call
with reference arguments of convention `c`, modes `modes` and parameter words `ws`, when the
callee's meaning gives `out` there: the hook's precondition holds, the hook leaves the meaning's
world and costs at most `bound`, and in a running world it keeps every byte outside the writable
ranges `lent`, returns the declared result, and holds each `&mut` parameter's final value at its
referent with the full cells of its value in `penv` still full. This is proof-only evidence. -/
structure RefSigHookAnswers (c : SigConv) {ps os : List Ty} (modes : RModes ps os) (penv : Env ps)
    (r : Ty) (hk : CallHook) (out : (Ty.pair r (.tup os)).carrier × World) (bound : Nat)
    (lent : List (Nat × Nat)) (ws : List UInt64) (rp : UInt64) (vs : List UInt64) (h : Heap)
    (w : World) : Prop where
  /-- the call meets the hook's precondition -/
  pre : hk.pre vs h w
  /-- the hook leaves the world of the callee's meaning -/
  world : (hk.out vs h w).world = out.2
  /-- the hook costs at most the callee's bound -/
  cost : hk.cost vs h w ≤ bound
  /-- in a running world the hook keeps every byte outside the writable ranges -/
  keeps : (hk.out vs h w).world.halted = false → ∀ a, a < 2 ^ 64 → (∀ x ∈ lent, ¬ InR x.1 x.2 a) →
    (hk.out vs h w).mem (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- in a running world the hook returns the meaning's declared result -/
  result : (hk.out vs h w).world.halted = false → SigRetAt c r out.1.1 rp (hk.out vs h w)
  /-- in a running world each `&mut` parameter's final value is at its referent -/
  outs : (hk.out vs h w).world.halted = false → modes.FinalAt (hk.out vs h w).mem penv out.1.2 ws 0

/-- The hook `hk` realizes the meaning `sem` of a function with parameters `ps` of modes `modes`,
declared result `r`, precondition `req`, convention `c` and call charge `bound`. From every running
entry whose parameter words `ws` and memory hold a well-formed environment `penv` that meets `req`, where a
reference parameter's word is the address of bytes that represent its referent, and whose writable
ranges are apart from each other and from the shared referents, the hook answers as the meaning
does (`RefSigHookAnswers`) within the charge at `penv`. This is proof-only evidence. -/
def RefSigHookSound (c : SigConv) {ps os : List Ty} {r : Ty} (modes : RModes ps os)
    (req : Env ps → Prop) (sem : Env ps → World → (Ty.pair r (.tup os)).carrier × World)
    (bound : CallCost ps) (hk : CallHook) : Prop :=
  ∀ (penv : Env ps) (ws : List UInt64) (rp : UInt64) (h : Heap) (w : World),
    ArgsHold c.wordParam h penv ws 0 → penv.wf → req penv → w.halted = false →
    RefRangesApart (refLent c modes r penv ws rp) (modes.shrRanges penv ws 0) →
    RefSigHookAnswers c modes penv r hk (sem penv w) (min (bound.atArgs penv) bound.ceil)
      (refLent c modes r penv ws rp) ws rp (sigWords c ws rp) h w

/-- The convention `c` passes as a word only owned parameters of modes `modes`, since the call
passes a reference argument as the address of its place. -/
def RefConvFits (c : SigConv) {ps os : List Ty} (modes : RModes ps os) : Prop :=
  ∀ j, c.wordParam j = true → modes.kinds[j]? = some .own

/-- The run setting `run` hooks the callee of a call with reference arguments of modes `modes` of
member `m`, at the member's target in `cs`, with a hook that realizes the member's meaning within
its charge (`RefSigHookSound`), and the target's convention fits the member's types and the modes.
This is proof-only evidence. -/
def CallRefSigOk (run : RunSetting) (cs : Callees fnSigs) {ps os : List Ty} {r : Ty}
    {req : Env ps → Prop} (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs) (modes : RModes ps os) :
    Prop :=
  (cs.targets.getD m.idx default).conv.Fits ps r ∧ RefConvFits (cs.targets.getD m.idx default).conv modes ∧
    ∃ hk, run.callHook (importCallee (cs.targets.getD m.idx default) ps r) = some hk ∧
      RefSigHookSound (cs.targets.getD m.idx default).conv modes req (cs.sems.get m) (cs.costs.get m) hk

/-- The lowered call with reference arguments by signature of member `m` simulates the Core call
`.callRef m args k`, as `MSoundAt` asks, when the memory lowering accepts it, the run hooks its
callee as `CallRefSigOk` says at the arguments' modes, and the continuation simulates.
`lowerCallRefSig_sound` proves it. -/
def LowerCallRefSig.Statement : Prop :=
  ∀ (run : RunSetting) {fnSigs : List FSig} (cs : Callees fnSigs) {varTypes ps os : List Ty}
    {r u : Ty} {req : Env ps → Prop} (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs)
    (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u),
    (Exp.callRef m args k).memOk = true → CallRefSigOk run cs m args.rmodes → MSoundAt run k cs →
    MSoundAt run (.callRef m args k) cs

theorem RangeApart.symm {x y : Nat × Nat} (h : RangeApart x y) : RangeApart y x :=
  fun a hy hx => h a hx hy

/-- A range apart from `y` stays apart from `y` when it is shortened. -/
theorem RangeApart.mono {a n k : Nat} {y : Nat × Nat} (h : RangeApart (a, n) y) (hk : k ≤ n) :
    RangeApart (a, k) y :=
  fun x hx hy => h x (by unfold InR at hx ⊢; omega) hy

/-! ## The reference arguments at a call by signature

A call by signature passes a reference argument as the address of its place, so the hook reads and
writes the place's storage as one range. The memory lowering accepts such a call only when no
`&mut` argument is a slice and no argument place is a whole view, so the storage of a `&mut`
argument is a plain range of the bytes of its type, and that of a shared view is the range of the
cells its length argument counts, which are the bytes its callee reads (`Ty.lenBytes`,
`RArgs.RefsLive`). -/

section
variable {varTypes : List Ty} {S : List SI} {env : Env varTypes} {wp : Nat → Bool} {f : Frame}

/-- The storage of an argument place has no extent, or the place is a slice. -/
def _root_.Millipede.Place.ExtSlice {t : Ty} (S : List SI) (env : Env varTypes) (p : Place varTypes t) :
    Prop :=
  (p.argSI S env).ext = none ∨ p.isRange = true

/-- The storage of each reference argument place is live in the block state `bl` and outside its
free part from `free` on, and it holds the bytes its callee reads when the length parameter before
it holds `len`. Its storage is a plain range of the bytes of its type or a slice's extent. This is
proof-only evidence. -/
def _root_.Millipede.RArgs.RefsLive (bl : Blocks) (free : Nat) (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → Nat → Prop
  | _, _, .nil, _ => True
  | _, _, .own (t := t) a as, _ => as.RefsLive bl free S env (t.num (a.denote env))
  | _, _, .shr (t := t) p as, len | _, _, .mut (t := t) p as, len =>
    (p.argSI S env).Live bl free t ∧ p.ExtSlice S env ∧
      t.lenBytes len ≤ (p.argSI S env).sz t ∧ as.RefsLive bl free S env 0

/-- The bytes that a callee reads of a shared referent are at most its type's. -/
theorem _root_.Millipede.Ty.lenBytes_le (t : Ty) (len : Nat) : t.lenBytes len ≤ t.size := by
  unfold Ty.lenBytes; split <;> omega

/-- A word's bytes denote its number. -/
theorem _root_.Millipede.Ty.num_usize (x : Ty.usize.carrier) : Ty.usize.num x = x.toNat := by
  simp [Ty.num, Data.encodeBytes, Data.encode, natOfBytes_natBytes]

/-- Two variables of one type at the same position are the same. -/
theorem _root_.Millipede.Mem.eq_of_idx_same {t : Ty} :
    ∀ {varTypes : List Ty} (m m' : Mem t varTypes), m.idx = m'.idx → m = m'
  | _ :: _, .here, .here, _ => rfl
  | _ :: _, .there m, .there m', h => by rw [Mem.eq_of_idx_same m m' (by simpa [Mem.idx] using h)]
  | _ :: _, .here, .there _, h => by simp [Mem.idx] at h
  | _ :: _, .there _, .here, h => by simp [Mem.idx] at h

/-- Two atoms with the same key, the second a word, denote the same number. -/
theorem _root_.Millipede.Atom.num_of_lenKey {t : Ty} (env : Env varTypes) :
    (a : Atom varTypes t) → (l : Atom varTypes .usize) → a.lenKey = l.lenKey →
      t.num (a.denote env) = (l.denote env).toNat
  | .var m, .var m', h => by
    simp only [Atom.lenKey, Sum.inl.injEq] at h
    obtain rfl := Mem.ty_eq m m' h
    obtain rfl := Mem.eq_of_idx_same m m' h
    exact Ty.num_usize _
  | .lit v, .lit v', h => by
    simp only [Atom.lenKey, Sum.inr.injEq] at h
    simp only [Atom.denote, Ty.num, h]
    exact Ty.num_usize v'
  | .var _, .lit _, h | .lit _, .var _, h => by simp [Atom.lenKey] at h

/-- The storage of an argument place without an extent, or of a slice, holds bytes that represent
the argument's value over the whole layout of its type. -/
theorem _root_.Millipede.Place.arg_repr {bp n : Nat} {locs : List Loc} {W : List Bool} {h : Heap}
    (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {t : Ty} (p : Place varTypes t)
    (hg : p.ArgGood locs S env) (hx : p.ExtSlice S env) :
    Data.reprBytes (p.get env) (rd h (p.argSI S env).A t.size) := by
  rcases hx with hn | hr
  · exact (p.arg_get' hl henv hg).exact (Place.argSI_hole S env p) hn
  · cases p <;> simp only [Place.isRange, Bool.false_eq_true] at hr <;>
      exact VarRel.exact_slots (Place.arg_get' hl henv _ hg) (Place.argSI_hole S env _)

/-- A place that is not a slice and is not a whole view has storage with no extent. -/
theorem argSI_ext_none {t : Ty} (p : Place varTypes t) (hr : p.isRange = false) (hx : p.ExtOk S) :
    (p.argSI S env).ext = none := by
  cases p <;> simp_all [Place.argSI, Place.isRange, Place.ExtOk, Place.isVarAt, Place.root]

/-- The bytes that a callee reads of a shared argument place, when its length parameter holds
`len`, are at most its storage's: all of a place without an extent has, and of a view `p[lo..lo+len]`
the first `len` cells, which its extent holds. -/
theorem _root_.Millipede.Place.lenBytes_le_sz {t : Ty} (p : Place varTypes t) (len : Nat)
    (hx : p.ExtSlice S env)
    (hl : p.isRange = true → ∀ l, p.lenAtom? = some l → len = (l.denote env).toNat) :
    t.lenBytes len ≤ (p.argSI S env).sz t := by
  rcases hx with hn | hr
  · rw [SI.sz_none hn]; exact t.lenBytes_le len
  · cases p <;> simp only [Place.isRange, Bool.false_eq_true] at hr <;>
      obtain rfl := hl rfl _ rfl <;>
      -- a view's extent is its `len` cells, which is what its callee reads
      (simp only [Place.argSI, SI.sz, SI.lim]
       exact (show min _ (Ty.size _ * _) ≤ min _ _ by rw [Nat.mul_comm]; omega))

/-- The argument places of a call that passes no whole view, and passes each view `p[lo..lo+len]`
after the length argument `len` (`RArgs.lensOk`), at a caller that meets `CallerAt`, have live
storage that holds the bytes their callee reads. `key` is the key of the argument before the first
one and `len` the number it denotes. -/
theorem _root_.Millipede.RArgs.refsLive_of {bl : Blocks} {bp n : Nat} {locs : List Loc}
    {W : List Bool} {h : Heap} (HC : CallerAt bl bp n varTypes locs S W env h) {P : Nat → Bool}
    (hV : VS S P) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) {len : Nat} (key : Option (Nat ⊕ List UInt8))
      (j : Nat), as.Good locs S env → as.lensOk key = true →
      (∀ l : Atom varTypes .usize, key = some l.lenKey → len = (l.denote env).toNat) →
      (∀ i, P i = true → as.VSafe i (fun _ => false) (fun _ => false) j = true) →
      as.RefsLive bl (bp + n) S env len
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .own a as, _, _, j, hg, hl, _, hs =>
    RArgs.refsLive_of HC hV as _ (j + 1) hg.2
      (by simpa [RArgs.lensOk] using hl) (fun l hk => Atom.num_of_lenKey env a l (by simpa using hk))
      fun i hi => by
        have := hs i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.2
  | _, _, .shr p as, len, _, j, hg, hl, hk, hs | _, _, .mut p as, len, _, j, hg, hl, hk, hs => by
    -- a place that is not a slice has storage without an extent, as its uses say
    have hx : p.ExtOk S := VS.place p hV fun i hi => by
      have := hs i hi
      simp only [RArgs.VSafe, Place.VSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_false, Bool.false_eq_true, or_false] at this
      exact this.1.2
    simp only [RArgs.lensOk, Bool.and_eq_true] at hl
    -- a view's length argument is the view's own length atom
    have hlen : p.isRange = true → ∀ l, p.lenAtom? = some l → len = (l.denote env).toNat :=
      fun _ l hpl => hk l (by simpa [hpl] using hl.1)
    have X : p.ExtSlice S env := by
      cases e : p.isRange
      · exact Or.inl (argSI_ext_none p e hx)
      · exact Or.inr e
    exact ⟨p.argSI_live HC hg.1, X, p.lenBytes_le_sz _ X hlen,
      RArgs.refsLive_of HC hV as (len := 0) none (j + 1) hg.2 hl.2 (fun _ h => by cases h)
        fun i hi => by
          have := hs i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.2⟩

/-- A place's live storage starts below the top of the address space. -/
theorem argSI_lt {bl : Blocks} {free : Nat} {t : Ty} {s : SI} (hsep : bl.Sep) (hl : s.Live bl free t) :
    s.A + s.sz t < 2 ^ 64 := hl.1.lt hsep

/-- After the argument passing of a call by signature, the argument words and memory `h` hold the
parameters: an owned word argument's word holds its value, an owned argument passed by address is
its copy at `bp + d`, and a reference argument's word is the address of its place, whose bytes
represent its value. The parameters that `wp` marks as words are owned. -/
theorem _root_.Millipede.RArgs.argsHold_of {bl : Blocks} {free : Nat} {h : Heap} {bp n : Nat}
    {locs : List Loc} {W : List Bool} (hl : Lay bp n varTypes locs S W)
    (henv : MEnvRel h bp env locs S) (hsep : bl.Sep) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) {len : Nat} (d j : Nat), as.Words wp env S f (bp + d) j →
      as.TempsOk wp h bp S env d j → as.Good locs S env → as.RefsLive bl free S env len →
      (∀ i, wp (j + i) = true → as.rmodes.kinds[i]? = some .own) →
      bp + d + as.temps wp j < 2 ^ 64 → ArgsHold wp h (as.denote env) (argWords f ps j) j
  | _, _, .nil, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) a as, _, d, j, hw, hT, hg, hr, hk, hA => by
    simp only [RArgs.temps] at hA
    simp only [RArgs.denote, argWords, ArgsHold]
    refine ⟨?_, RArgs.argsHold_of hl henv hsep as (d + if wp j then 0 else t.size) (j + 1)
      (by rw [← Nat.add_assoc]; exact hw.2.2) hT.2 hg.2 hr (fun i hi => by
        have := hk (i + 1) (by rwa [Nat.add_right_comm] at hi)
        simpa [RArgs.rmodes, RModes.kinds] using this) (by omega)⟩
    cases hj : wp j
    · simp only [Bool.false_eq_true, ite_false]
      rw [hw.2.1 hj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by simp only [hj] at hA; omega)]
      exact hT.1 hj
    · simp only [ite_true]; exact hw.1 hj
  | _, _, .shr (t := t) p as, _, d, j, hw, hT, hg, hr, hk, hA
  | _, _, .mut (t := t) p as, _, d, j, hw, hT, hg, hr, hk, hA => by
    simp only [RArgs.temps] at hA
    simp only [RArgs.denote, argWords, ArgsHold]
    have hj : wp j = false := by
      cases e : wp j
      · rfl
      · have := hk 0 (by simpa using e); simp [RArgs.rmodes, RModes.kinds] at this
    have hlt := argSI_lt hsep hr.1
    refine ⟨?_, RArgs.argsHold_of hl henv hsep as d (j + 1) hw.2 hT hg.2 hr.2.2.2 (fun i hi => by
        have := hk (i + 1) (by rwa [Nat.add_right_comm] at hi)
        simpa [RArgs.rmodes, RModes.kinds] using this) hA⟩
    simp only [hj, Bool.false_eq_true, ite_false]
    rw [hw.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact p.arg_repr hl henv hg.1 hr.2.1

/-- Proof-only evidence about the ranges that a call with reference arguments lends its callee: the
writable ranges `lent` and the read-only ranges `shared`, where the copies lie in `[A, A₁)` of the
running block's free part `[free, E)`. -/
structure LentFacts (free E A A₁ : Nat) (inMut : Nat → Prop) (lent shared : List (Nat × Nat)) :
    Prop where
  /-- the writable ranges share no byte -/
  apart : lent.Pairwise RangeApart
  /-- no writable range shares a byte with a read-only one -/
  cross : ∀ x ∈ lent, ∀ y ∈ shared, RangeApart x y
  /-- a writable range is a copy in `[A, A₁)` or lies in the `&mut` places outside the free part -/
  lentIn : ∀ x ∈ lent, (A ≤ x.1 ∧ x.1 + x.2 ≤ A₁) ∨
    ∀ a, InR x.1 x.2 a → (a < free ∨ E ≤ a) ∧ inMut a
  /-- a read-only range lies outside the free part -/
  sharedOut : ∀ y ∈ shared, ∀ a, InR y.1 y.2 a → a < free ∨ E ≤ a
  /-- no range runs past the top of the address space -/
  bound : ∀ x ∈ lent ++ shared, x.1 + x.2 ≤ 2 ^ 64

/-- The storage `s` of a reference argument, outside the free part `[free, E)`, shares no byte with
a copy of a later argument, nor with the storage of a later reference argument that `RefsApart`
separates from it: every later `&mut` one, and every later one when `w` says that `s` is
writable. -/
theorem _root_.Millipede.RArgs.refsApart_ranges {bl : Blocks} {free E : Nat} (hsep : bl.Sep)
    {s : SI} {t : Ty} {w : Bool} (hs : ∀ a, s.In t a → a < free ∨ E ≤ a) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) {len : Nat} (A j : Nat), as.Words wp env S f A j →
      as.RefsApart S env s t w → as.RefsLive bl free S env len → free ≤ A → A + as.temps wp j ≤ E →
      E < 2 ^ 64 →
      (∀ y ∈ as.rmodes.mutRanges wp (as.denote env) (argWords f ps j) j len,
        RangeApart (s.A, s.sz t) y) ∧
      (w = true → ∀ y ∈ as.rmodes.shrRanges (as.denote env) (argWords f ps j) len,
        RangeApart (s.A, s.sz t) y)
  | _, _, .nil, _, _, _, _, _, _, _, _, _ => by simp [RArgs.rmodes, RModes.mutRanges, RModes.shrRanges]
  | _, _, .own (t := t') _ as, _, A, j, hw, hR, hr, hfA, hAE, hE => by
    simp only [RArgs.temps] at hAE
    obtain ⟨ih1, ih2⟩ := RArgs.refsApart_ranges hsep hs as _ (j + 1) hw.2.2 hR hr (by omega)
      (by omega) hE
    simp only [RArgs.rmodes, RArgs.denote, Env.tail_cons, argWords, RModes.mutRanges,
      RModes.shrRanges, List.mem_append]
    refine ⟨fun y hy => ?_, ih2⟩
    rcases hy with hy | hy
    · cases hj : wp j <;> simp only [hj, Bool.false_eq_true, ite_false, ite_true,
        List.mem_singleton, List.not_mem_nil] at hy hAE
      subst hy
      rw [hw.2.1 hj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      intro a ha hb
      have := hs a (SI.In_iff.2 ha)
      unfold InR at hb; omega
    · exact ih1 y hy
  | _, _, .shr (t := t') q as, _, A, j, hw, hR, hr, hfA, hAE, hE
  | _, _, .mut (t := t') q as, _, A, j, hw, hR, hr, hfA, hAE, hE => by
    simp only [RArgs.temps] at hAE
    obtain ⟨ih1, ih2⟩ := RArgs.refsApart_ranges hsep hs as A (j + 1) hw.2 hR.2 hr.2.2.2 hfA hAE hE
    have hlt := argSI_lt hsep hr.1
    -- the place's own range, or a part of it, apart from `s` as `RefsApart` says
    have hq : ∀ (wh : Bool) (k : Nat), k ≤ (q.argSI S env).sz t' →
        (wh = true → ∀ x, s.In t x → ¬ (q.argSI S env).In t' x) → wh = true →
        RangeApart (s.A, s.sz t) (((UInt64.ofNat (q.argSI S env).A).toNat), k) := by
      intro wh k hk h1 h2 a ha hb
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hb
      exact h1 h2 a (SI.In_iff.2 ha) (SI.In_iff.2 (by unfold InR at hb ⊢; omega))
    simp only [RArgs.rmodes, RArgs.denote, Env.tail_cons, argWords, RModes.mutRanges,
      RModes.shrRanges, List.mem_cons]
    rw [hw.1]
    first
      | exact ⟨ih1, fun hwt y hy => hy.elim (fun e => e ▸ hq w _ hr.2.2.1 (fun h' => hR.1 h') hwt)
          (ih2 hwt y)⟩
      | exact ⟨fun y hy => hy.elim (fun e => e ▸ hq true _ hr.2.2.1 (fun _ => hR.1) rfl) (ih1 y), ih2⟩

/-- The ranges that a call by signature lends its callee, with the parameters' words in the
scratch slots as the argument passing leaves them, meet `LentFacts` for the free part `[bp + n, E)`
of the caller's running block. The copies follow one another from `A`, a reference argument's range
is its place's storage, and the borrow checker separates the places (`RArgs.refsApart_ref`). -/
theorem _root_.Millipede.RArgs.lent_ranges {bl : Blocks} {bp n : Nat} {locs : List Loc}
    {W : List Bool} {h : Heap} (HC : CallerAt bl bp n varTypes locs S W env h) {A₁ : Nat}
    (hA₁ : A₁ ≤ bl.cur.base.toNat + bl.cur.size) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) {len : Nat} (A j : Nat), as.Words wp env S f A j →
      as.Good locs S env → as.ExtOk S → as.Sep → as.mutW W → as.RefsLive bl (bp + n) S env len →
      bp + n ≤ A → A + as.temps wp j ≤ A₁ →
      LentFacts (bp + n) (bl.cur.base.toNat + bl.cur.size) A A₁ (as.InMut S env ·)
        (as.rmodes.mutRanges wp (as.denote env) (argWords f ps j) j len)
        (as.rmodes.shrRanges (as.denote env) (argWords f ps j) len)
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _, _ => by
    constructor <;> simp [RArgs.rmodes, RModes.mutRanges, RModes.shrRanges]
  | _, _, .own (t := t) _ as, _, A, j, hw, hg, hx, hs, hm, hr, hfA, hA => by
    have hE := HC.sep.2 bl.cur List.mem_cons_self
    simp only [RArgs.temps] at hA
    have ih := RArgs.lent_ranges HC hA₁ as _ (j + 1) hw.2.2 hg.2 hx.2 hs hm hr (by omega) (by omega)
    simp only [RArgs.rmodes, RArgs.denote, Env.tail_cons, argWords, RModes.mutRanges,
      RModes.shrRanges, RArgs.InMut]
    cases hj : wp j
    · -- an owned argument passed as the address of its copy at `A`
      simp only [hj, Bool.false_eq_true, ite_false] at hA ih ⊢
      rw [hw.2.1 hj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      refine ⟨List.pairwise_cons.2 ⟨fun y hy a ha hb => ?_, ih.apart⟩, fun x hx' => ?_, fun x hx' => ?_,
        ih.sharedOut, fun x hx' => ?_⟩
      · rcases ih.lentIn y hy with hy' | hy'
        · unfold InR at ha hb; omega
        · have := (hy' a hb).1; unfold InR at ha; omega
      · rcases List.mem_cons.1 hx' with rfl | hx'
        · exact fun y hy a ha hb => by have := ih.sharedOut y hy a hb; unfold InR at ha; omega
        · exact ih.cross x hx'
      · rcases List.mem_cons.1 hx' with rfl | hx'
        · exact Or.inl ⟨Nat.le_refl _, by omega⟩
        · exact (ih.lentIn x hx').imp (fun h' => ⟨by omega, h'.2⟩) id
      · rcases List.mem_cons.1 hx' with rfl | hx'
        · simp only; omega
        · exact ih.bound x hx'
    · -- an owned word argument, which lends nothing
      simp only [hj, ite_true, List.nil_append, Nat.add_zero] at hA ih ⊢
      exact ih
  | _, _, .shr (t := t) q as, len, A, j, hw, hg, hx, hs, hm, hr, hfA, hA
  | _, _, .mut (t := t) q as, len, A, j, hw, hg, hx, hs, hm, hr, hfA, hA => by
    have hE := HC.sep.2 bl.cur List.mem_cons_self
    simp only [RArgs.temps] at hA
    have ih := RArgs.lent_ranges HC hA₁ as A (j + 1) hw.2 hg.2 hx (by exact hs.2)
      (by first | exact hm.2 | exact hm) hr.2.2.2 hfA hA
    have hlt := argSI_lt HC.sep hr.1
    -- the place's storage lies outside the free part and is apart from the later arguments
    have hout : ∀ a, (q.argSI S env).In t a → a < bp + n ∨ bl.cur.base.toNat + bl.cur.size ≤ a :=
      fun a ha => hr.1.lt ha
    have hap := RArgs.refsApart_ref HC.lay HC.envRel q hg.1
      (fun e => by first | exact hm.1 | cases e) as hg.2 hx hs.1 (by first | exact hm.2 | exact hm)
    obtain ⟨hR1, hR2⟩ := RArgs.refsApart_ranges HC.sep hout as A (j + 1) hw.2 hap hr.2.2.2 hfA
      (by omega) (by omega)
    simp only [RArgs.rmodes, RArgs.denote, Env.tail_cons, argWords, RModes.mutRanges,
      RModes.shrRanges, RArgs.InMut]
    rw [hw.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hrb := hr.2.2.1
    first
      | -- a shared reference: its range, the bytes its callee reads, is read-only
        exact ⟨ih.apart, fun x hx' y hy => (List.mem_cons.1 hy).elim
            (fun e => e ▸ fun a ha hb => (hR1 x hx') a (by unfold InR at hb ⊢; omega) ha)
            (ih.cross x hx' y),
          ih.lentIn, fun y hy a ha => (List.mem_cons.1 hy).elim
            (fun e => by subst e; exact hout a (SI.In_iff.2 (by unfold InR at ha ⊢; omega)))
            (fun hy => ih.sharedOut y hy a ha),
          fun x hx' => by
            rcases List.mem_append.1 hx' with hx' | hx'
            · exact ih.bound x (List.mem_append.2 (Or.inl hx'))
            · rcases List.mem_cons.1 hx' with rfl | hx'
              · simp only; omega
              · exact ih.bound x (List.mem_append.2 (Or.inr hx'))⟩
      | -- a `&mut` reference: its range, the bytes its callee writes, lies in its storage
        have hin : ∀ a, InR (q.argSI S env).A (t.lenBytes len) a → (q.argSI S env).In t a :=
          fun a ha => SI.In_iff.2 (by unfold InR at ha ⊢; omega)
        exact ⟨List.pairwise_cons.2 ⟨fun y hy => (hR1 y hy).mono hrb, ih.apart⟩,
          fun x hx' y hy => (List.mem_cons.1 hx').elim
            (fun e => e ▸ (hR2 rfl y hy).mono hrb) (fun hx' => ih.cross x hx' y hy),
          fun x hx' => (List.mem_cons.1 hx').elim
            (fun e => Or.inr fun a ha => by
              subst e; exact ⟨hout a (hin a ha), Or.inl (hin a ha)⟩)
            (fun hx' => (ih.lentIn x hx').imp id fun h' a ha => ⟨(h' a ha).1, Or.inr (h' a ha).2⟩),
          ih.sharedOut, fun x hx' => by
            rcases List.mem_append.1 hx' with hx' | hx'
            · rcases List.mem_cons.1 hx' with rfl | hx'
              · simp only; omega
              · exact ih.bound x (List.mem_append.2 (Or.inl hx'))
            · exact ih.bound x (List.mem_append.2 (Or.inr hx'))⟩

/-- With the result's range `R` at `A₁`, when the result comes back through memory, the ranges
lent to the callee are apart (`RefRangesApart`), and a byte outside the free part and outside the
`&mut` places lies in none of them. -/
theorem LentFacts.refLent {free E A A₁ : Nat} {inMut : Nat → Prop} {lent shared : List (Nat × Nat)}
    (L : LentFacts free E A A₁ inMut lent shared) (hfA : free ≤ A) (hAA : A ≤ A₁) (hA₁ : A₁ ≤ E) (hE : E ≤ 2 ^ 64)
    (b : Bool) {R : Nat × Nat} (hR : b = true → R.1 = A₁ ∧ A₁ + R.2 ≤ E) :
    RefRangesApart ((if b then [R] else []) ++ lent) shared ∧
      ∀ a, (a < free ∨ E ≤ a) → ¬ inMut a →
        ∀ x ∈ (if b then [R] else []) ++ lent, ¬ InR x.1 x.2 a := by
  -- a byte outside the free part and the `&mut` places is in no lent range
  have hlent : ∀ a, (a < free ∨ E ≤ a) → ¬ inMut a → ∀ x ∈ lent, ¬ InR x.1 x.2 a :=
    fun a ha hn x hx hx' => (L.lentIn x hx).elim (fun h' => by unfold InR at hx'; omega)
      fun h' => hn (h' a hx').2
  cases b
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    exact ⟨⟨L.apart, L.cross, L.bound⟩, hlent⟩
  -- the result's range lies in the free part above the copies
  obtain ⟨h1, h2⟩ := hR rfl
  have hRl : ∀ x ∈ lent, RangeApart R x := fun x hx a ha hb => (L.lentIn x hx).elim
    (fun h' => by unfold InR at ha hb; omega) fun h' => by
      have := (h' a hb).1; unfold InR at ha; omega
  have hRs : ∀ y ∈ shared, RangeApart R y := fun y hy a ha hb => by
    have := L.sharedOut y hy a hb; unfold InR at ha; omega
  simp only [ite_true, List.singleton_append]
  refine ⟨⟨List.pairwise_cons.2 ⟨hRl, L.apart⟩, fun x hx => (List.mem_cons.1 hx).elim
      (fun e => e ▸ hRs) (L.cross x), fun x hx => ?_⟩, fun a ha hn x hx => (List.mem_cons.1 hx).elim
      (fun e => by subst e; unfold InR; omega) (hlent a ha hn x)⟩
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact L.bound x (List.mem_append.2 (Or.inl hx))
  · exact L.bound x (List.mem_append.2 (Or.inr hx))

/-- The bytes `C` are read back from the middle of `B ++ P ++ C ++ Q`. -/
theorem slice_mid (B P C Q : List UInt8) :
    slice (B ++ P ++ C ++ Q) (B.length + P.length) C.length = C := by
  simp [slice, List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (Nat.le_add_right B.length P.length)]

/-- A memory `m` that holds each `&mut` parameter's final value at its referent, as the hook
leaves it (`RModes.FinalAt`), holds the handed-back tuple's in-place components at the argument
places for some bytes `TB` that represent the tuple (`RArgs.CompAt`), which is what the write-back
of the memory lowering reads. -/
theorem _root_.Millipede.RArgs.final_compAt {bl : Blocks} {free : Nat} (hsep : bl.Sep) {m : Heap} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) {len : Nat} (A j : Nat) (outs : (Ty.tup os).carrier),
      as.Words wp env S f A j → as.RefsLive bl free S env len →
      as.rmodes.FinalAt m (as.denote env) outs (argWords f ps j) len →
      ∃ TB : List UInt8, Data.reprBytes outs TB ∧ as.CompAt S env m TB
  | _, _, .nil, _, _, _, outs, _, _, _ => ⟨_, Data.reprBytes_encode outs, trivial⟩
  | _, _, .own _ as, _, _, j, outs, hw, hr, hfin =>
    RArgs.final_compAt hsep as _ (j + 1) outs hw.2.2 hr hfin
  | _, _, .shr _ as, _, A, j, outs, hw, hr, hfin =>
    RArgs.final_compAt hsep as A (j + 1) outs hw.2 hr.2.2.2 hfin
  | _, _, .mut (t := t) (os := os') p as, _, A, j, outs, hw, hr, hfin => by
    simp only [RArgs.rmodes, RArgs.denote, argWords, RModes.FinalAt, Env.tail_cons] at hfin
    obtain ⟨hB1, -, hfin⟩ := hfin
    obtain ⟨TB', hTB', hc'⟩ := RArgs.final_compAt hsep as A (j + 1) outs.2 hw.2 hr.2.2.2 hfin
    have hlt := argSI_lt hsep hr.1
    rw [hw.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hB1
    -- the tuple's bytes: the place's bytes, padding, the rest's bytes, padding
    have h1 := fst_le_sndOff t (Ty.tup os')
    have h2 := sndOff_add_le t (Ty.tup os')
    have hl2 : TB'.length = (Ty.tup os').size := Data.reprBytes_length hTB'
    let off := fieldOff (Data.shape (t.carrier × (Ty.tup os').carrier)) 1
    let B1 := rd m (p.argSI S env).A t.size
    let TB := B1 ++ List.replicate (off - t.size) 0 ++ TB' ++
      List.replicate ((Ty.pair t (Ty.tup os')).size - off - (Ty.tup os').size) 0
    have hs0 : slice TB 0 t.size = B1 := by
      simp [TB, B1, slice]
    have hs1 : slice TB off (Ty.tup os').size = TB' := by
      have e := slice_mid B1 (List.replicate (off - t.size) (0 : UInt8)) TB'
        (List.replicate ((Ty.pair t (Ty.tup os')).size - off - (Ty.tup os').size) 0)
      simp only [B1, rd_length, List.length_replicate, hl2,
        show t.size + (off - t.size) = off by omega] at e
      exact e
    refine ⟨TB, pair_of_slices outs.1 outs.2 TB (by simp [TB, B1]; omega) (hs0 ▸ hB1)
      (hs1 ▸ hTB'), ?_, hs1 ▸ hc'⟩
    -- the place's storage holds the first bytes of the referent's, with which `TB` starts
    rw [rdS_eq_rd]
    have hsz := SI.sz_le (p.argSI S env) t
    have e1 : slice TB 0 ((p.argSI S env).sz t) = (slice TB 0 t.size).take ((p.argSI S env).sz t) := by
      simp [slice, List.take_take, Nat.min_eq_left hsz]
    rw [e1, hs0]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsz
    simp only [B1, hk, rd_add]
    simp

/-- The handed-back values of the `&mut` arguments whose places have plain storage meet the
write-back condition of views (`RArgs.ViewBack`), which constrains only places with an extent. -/
theorem _root_.Millipede.RArgs.viewBack_of_refsLive {bl : Blocks} {free : Nat} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) {len : Nat} (outs : (Ty.tup os).carrier),
      as.RefsLive bl free S env len → as.ViewBack S env outs
  | _, _, .nil, _, _, _ => trivial
  | _, _, .own _ as, _, outs, hr => RArgs.viewBack_of_refsLive as outs hr
  | _, _, .shr _ as, _, outs, hr => RArgs.viewBack_of_refsLive as outs hr.2.2.2
  | _, _, .mut p as, _, outs, hr =>
    ⟨fun hv e he => by
      rcases hr.2.1 with hn | hrg
      · simp [hn] at he
      · cases p <;> simp [Place.isRange, Place.isVarAt] at hrg hv,
      RArgs.viewBack_of_refsLive as outs.2 hr.2.2.2⟩

/-- A `&mut` argument's handed-back value meets the write-back condition when, if it is a slice, its
cells below the view's length `len` are full. -/
theorem _root_.Millipede.Place.backOk_of_keep {t : Ty} (p : Place varTypes t) {v : t.carrier}
    {len : Nat} (hl : ∀ l, p.lenAtom? = some l → len = (l.denote env).toNat)
    (hk : ParamKind.ofRef t true = .slice true → OccsFull len (Data.occs v)) :
    p.backOk env v := by
  -- the handed-back view has its cells below the view's length full
  have gen : ∀ {T : Ty} {N : Nat} (v' : Slots T.carrier N) (len : Nat),
      OccsFull len (Data.occs v') → ∀ k, k < len → v'.isFull k = true := by
    intro T N v' len ⟨l, hl, hf⟩ k hk
    rw [Slots.occs_eq] at hl
    simp only [List.cons.injEq, Option.some.injEq, and_true] at hl
    rw [← Slots.getD_occ, hl]; exact hf k hk
  cases p with
  | range _ _ l | rangeS _ _ l => obtain rfl := hl l rfl; exact gen _ _ (hk rfl)
  | _ => trivial

/-- The handed-back values of the `&mut` arguments meet their write-back conditions when each slice
has the cells below its length full, as the hook's final values do (`RModes.FinalAt`), and each view
`p[lo..lo+len]` follows its length argument `len` (`RArgs.lensOk`). `key` is the key of the
argument before the first one and `len` the number it denotes. -/
theorem _root_.Millipede.RArgs.backOk_of_final {m : Heap} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (ws : List UInt64) (outs : (Ty.tup os).carrier)
      {len : Nat} (key : Option (Nat ⊕ List UInt8)), as.lensOk key = true →
      (∀ l : Atom varTypes .usize, key = some l.lenKey → len = (l.denote env).toNat) →
      as.rmodes.FinalAt m (as.denote env) outs ws len → as.backOk env outs
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .own a as, _ :: ws, outs, _, _, hl, _, hf =>
    RArgs.backOk_of_final as ws outs _ (by simpa [RArgs.lensOk] using hl)
      (fun l hk => Atom.num_of_lenKey env a l (by simpa using hk)) hf
  | _, _, .shr _ as, _ :: ws, outs, _, _, hl, _, hf => by
    simp only [RArgs.lensOk, Bool.and_eq_true] at hl
    exact RArgs.backOk_of_final as ws outs none hl.2 (fun _ h => by cases h) hf
  | _, _, .mut p as, _ :: ws, outs, _, _, hl, hk, hf => by
    simp only [RArgs.lensOk, Bool.and_eq_true] at hl
    exact ⟨p.backOk_of_keep (fun l hpl => hk l (by simpa [hpl] using hl.1)) hf.2.1,
      RArgs.backOk_of_final as ws outs.2 none hl.2 (fun _ h => by cases h) hf.2.2⟩
  | _, _, .own _ _, [], _, _, _, _, _, hf | _, _, .shr _ _, [], _, _, _, _, _, hf
  | _, _, .mut _ _, [], _, _, _, _, _, hf => by
    simp [RArgs.rmodes, RModes.FinalAt] at hf

end

/-! ## The simulation -/

section
variable {run : RunSetting}

/-- A call with reference arguments by signature simulates the Core call: `LowerCallRefSig.Statement`
holds. The argument passing runs as for a call with a body (`callRefArgs_pass`) and leaves the
parameters in the argument words (`RArgs.argsHold_of`), with the lent ranges apart
(`RArgs.lent_ranges`). The call then runs in one step as its hook (`MSimAt.hook_step`), which keeps
every protected byte because none lies in a lent range. The hook leaves each `&mut` parameter's
final value at its place, so memory represents the write-backs (`RArgs.final_compAt`,
`callRef_writeBack`), and the continuation runs with the result stored from the returned words
(`callRef_word_cont`) or written by the callee at the watermark (`callRef_cont`). -/
theorem lowerCallRefSig_sound : LowerCallRefSig.Statement := by
  intro run fnSigs cs varTypes ps os r u req m args k hp hok ihk tm shape d env kk f h w c bl H
  simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hm, hmo⟩, hlens⟩, -⟩, -⟩ := hp
  rw [FrameShape.code]; simp only [lowerM]
  obtain ⟨hF, hfits, hk, hhk, hS⟩ := hok
  generalize cs.targets.getD m.idx default = tg at hF hfits hhk hS ⊢
  rcases hh : run.hooks with _ | hooks
  · simp [RunSetting.callHook, hh] at hhk
  simp only [RunSetting.callHook, hh] at hhk
  -- the facts of the call site, and the argument passing
  have hroom := H.room
  simp only [Exp.ownData] at hroom
  have htb := args.temps_le_bytes tg.conv.wordParam 0
  have hbase := H.base
  have hE := H.sep.2 bl.cur List.mem_cons_self
  have F : CallRefArgsOk shape env args := CallRefArgsOk.of H hm H.lawful.1 H.safe.1
    (fun _ _ h => h.1) (fun i h => by simp only [Exp.noAddr, Bool.and_eq_true] at h; exact h.1)
    (fun i h => by simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1)
  obtain ⟨f₁, h₁, pass⟩ := callRefArgs_pass H F tg.conv.wordParam hF.words hF.slots (by omega)
  have HC : CallerAt bl shape.frameBase shape.frameBytes varTypes shape.locations shape.slotInfo
      shape.writable env h₁ := ⟨H.lay, pass.heapRep, H.live, by omega, H.sep⟩
  have hRL := RArgs.refsLive_of HC H.vs args (len := 0) none 0 F.good hlens (fun _ h => by cases h) fun i hi => by
    simp only [Exp.VSafe, Bool.and_eq_true] at hi; exact hi.1
  have hold := RArgs.argsHold_of H.lay pass.heapRep H.sep args shape.frameBytes 0 pass.words pass.temps
    F.good hRL (fun i hi => hfits i (by simpa using hi)) (by omega)
  -- the temporaries and the result's bytes, above the watermark
  let T := args.temps tg.conv.wordParam 0
  have L := RArgs.lent_ranges HC (A₁ := shape.frameBase + (shape.frameBytes + T)) (by omega) args _ 0
    pass.words F.good F.extOk H.frozen.1 H.restr.1 hRL (by omega) (by omega)
  have hLR := fun (rp : UInt64) (hR : tg.conv.retPtr = true →
      rp.toNat = shape.frameBase + (shape.frameBytes + T)) =>
    L.refLent (R := (rp.toNat, r.size)) (by omega) (by omega) (by omega) (by omega) tg.conv.retPtr
      fun e => ⟨hR e, by simp only; omega⟩
  -- a protected byte is outside the free part and the `&mut` places
  have hprot : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes
      shape.slotInfo shape.writable a →
      (a < shape.frameBase + shape.frameBytes ∨ bl.cur.base.toNat + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a := fun a ha =>
    ⟨by rw [hbase]; exact ha.1, fun e => ha.2.2
      (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)⟩
  have hkeep₁ : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes
      shape.slotInfo shape.writable a → InLive bl a → h₁ (UInt64.ofNat a) = h (UInt64.ofNat a) :=
    fun a ha hl => pass.outside a (hl.lt64 H.sep) (by unfold Prot at ha; unfold InR; omega)
  have A : ArmOk (.callRef m args k) k tm shape.writable :=
    { conf := by have := H.conf; cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using this
      restr := H.restr.2, lawful := H.lawful.2, frozen := H.frozen.2, avoids := fun _ _ h => h.2 }
  have hna : ∀ i, (Exp.callRef m args k).noAddr i = true → args.noAddr i = true := fun i h => by
    simp only [Exp.noAddr, Bool.and_eq_true] at h; exact h.1
  -- the Core call's outcome
  generalize hO : cs.sems.get m (args.denote env) w = O at hS
  have hsk := H.safe.2.2
  rw [hO] at hsk
  -- the caller's memory after the hook represents the write-backs
  have hback : ∀ (rp : UInt64) (out : HookOut), (tg.conv.retPtr = true →
      rp.toNat = shape.frameBase + (shape.frameBytes + T)) →
      (∀ a, a < 2 ^ 64 → (∀ x ∈ refLent tg.conv args.rmodes r (args.denote env) (argWords f₁ ps 0) rp,
        ¬ InR x.1 x.2 a) → out.mem (UInt64.ofNat a) = h₁ (UInt64.ofNat a)) →
      args.rmodes.FinalAt out.mem (args.denote env) O.1.2 (argWords f₁ ps 0) 0 →
      MEnvRel out.mem shape.frameBase (args.writeBack env O.1.2) shape.locations shape.slotInfo :=
    fun rp out hR hkeep hfin => by
      obtain ⟨TB, hTB, hcomp⟩ := RArgs.final_compAt H.sep args _ 0 O.1.2 pass.words hRL hfin
      exact callRef_writeBack H H.frozen.1 H.restr.1 hmo F pass.heapRep bl rfl rfl rfl H.sep
        (RArgs.backOk_of_final args _ O.1.2 none hlens (fun _ h => by cases h) hfin)
        (RArgs.viewBack_of_refsLive args O.1.2 hRL) hTB hcomp fun a hl ha hn =>
          hkeep a (hl.lt64 H.sep) ((hLR rp hR).2 a (by rw [hbase]; exact ha) hn)
  -- the frame after the hook, which writes only the scratch slots from `REXT`
  have hwB : ∀ (F : Frame) (vs : List UInt64), vs.length ≤ 2 → (F.writes REXT vs) BP = F BP :=
    fun F vs hv => Frame.writes_out _ _ _ _ (by simp only [REXT, BP]; omega)
  have hwF : ∀ (F : Frame) (vs : List UInt64), vs.length ≤ 2 → ∀ x, FR ≤ x → (F.writes REXT vs) x = F x :=
    fun F vs hv x hx => Frame.writes_out _ _ _ _ (by simp only [REXT, FR] at hx ⊢; omega)
  have hlen : ∀ (rp : UInt64) (out : HookOut), SigRetAt tg.conv r O.1.1 rp out →
      out.rets.length ≤ 2 := by
    intro rp out hret
    rw [hret.length]; unfold sigRet
    cases hrp : tg.conv.retPtr
    · rcases hF.ret hrp with hw2 | hz
      · simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at hw2
        simp [retSlots, hw2.2]
      · simp [retSlots, Ty.slotN, hz]
    · simp
  cases hrp : tg.conv.retPtr
  · -- the result's words come back in the scratch slots from `REXT` and are stored at the watermark
    simp only [Bool.false_eq_true, ite_false]
    have AN := hS (args.denote env) (argWords f₁ ps 0) (f₁ RRES) h₁ w hold H.safe.2.1.1 H.safe.2.1.2 H.notHalted
      (hLR (f₁ RRES) fun e => by simp [hrp] at e).1
    rw [hO, ← sigOps_eval] at AN
    refine (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted pass.runs pass.basePtr hkeep₁
      (MSimAt.hook_step (r₂ := k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
          (.cons O.1.1 (args.writeBack env O.1.2)) O.2) hh hhk H.notHalted AN.pre AN.cost
        (fun hx => by
          rw [AN.world] at hx ⊢; exact exec_halted run.oracle run.costModel k _ _ hx cs.halts)
        (fun hx a ha hl => AN.keeps hx a (hl.lt64 H.sep)
          ((hLR _ fun e => by simp [hrp] at e).2 a (hprot a ha).1 (hprot a ha).2))
        (fun hx => hwB _ _ (hlen _ _ (AN.result hx)))
        (fun hx x hx' _ => hwF _ _ (hlen _ _ (AN.result hx)) x hx') fun hx => ?_))).of_eq ?_ ?_ ?_
    · have hl2 := hlen _ _ (AN.result hx)
      have hret := AN.result hx
      have hwb := hback (f₁ RRES) _ (fun e => by simp [hrp] at e)
        (fun a ha hn => AN.keeps hx a ha hn) (AN.outs hx)
      simp only [SigRetAt, hrp, Bool.false_eq_true, ite_false] at hret
      have hWR := WordsRel.writes hret.2 hret.1 f₁ REXT
      have hB := (hwB _ _ hl2).trans pass.basePtr
      have hF' := fun x (hx : FR ≤ x) => (hwF _ _ hl2 x hx).trans (pass.runs.keep x hx)
      rw [AN.world] at hx ⊢
      rcases hF.ret hrp with hwr | hz
      · exact callRef_word_cont H A ihk hna
          (by simp only [refWordRet, Bool.and_eq_true] at hwr; exact hwr.1) (T := T) (by omega)
          hB hF' hwb hWR hsk hx kk _
      · -- a result of no bytes, of which nothing is stored
        have hn : r.slotN = 0 := by simp [Ty.slotN, hz]
        obtain ⟨B, hB', -⟩ := hret.2
        have hB0 : B = [] :=
          List.eq_nil_of_length_eq_zero (by rw [Data.reprBytes_length hB']; exact hz)
        subst hB0
        rw [hn]
        exact MSimAt.runs hx (Runs.skip _ _) rfl (fun _ _ _ => rfl)
          (callRef_cont H A ihk hna (T := T) (by omega) hB hF' hwb
            (by show Data.reprBytes _ (rd _ _ r.size); rw [hz]; exact hB') hsk hx kk _)
    all_goals simp only [Exp.exec, Tick.cost, RArgs.cost, Tl.hb_up, hO]
    omega
  · -- the callee writes the result at the watermark above the temporaries
    simp only [ite_true]
    have hb₁ : f₁ BP = UInt64.ofNat shape.frameBase := pass.basePtr.trans H.bpOk
    refine (MSimAt.tick (r := ⟨(k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
        (.cons O.1.1 (args.writeBack env O.1.2)) O.2).val, (k.exec run.oracle cs.sems run.costModel
        cs.costs tm.up.hb (.cons O.1.1 (args.writeBack env O.1.2)) O.2).world,
        min ((cs.costs.get m).atArgs (args.denote env)) (cs.costs.get m).ceil +
        (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
        (.cons O.1.1 (args.writeBack env O.1.2)) O.2).steps⟩) H.notHalted
      (MSimAt.runs H.notHalted pass.runs pass.basePtr hkeep₁
      (MSimAt.runs H.notHalted (Runs.bin _ _ _ _ _ _) (Frame.set_ne _ _ (by decide))
        (fun _ _ _ => rfl) ?_))).of_eq ?_ ?_ ?_
    · generalize hF₁ : f₁.set RRES (BinOp.add.eval ((Operand.slot BP).eval f₁)
          ((Operand.imm (UInt64.ofNat (shape.frameBytes + T))).eval f₁)) = F₁
      have hws : argWords F₁ ps 0 = argWords f₁ ps 0 := by
        rw [← hF₁]
        exact argWords_congr ps 0 fun j' _ => Frame.set_ne _ _ (by simp only [RRES, RY, REXT]; omega)
      have hR : F₁ RRES = UInt64.ofNat (shape.frameBase + (shape.frameBytes + T)) := by
        rw [← hF₁, Frame.set_same]; simp only [BinOp.eval, eval_slot, eval_imm, hb₁, ofNat_add_ofNat]
      have hRn : (F₁ RRES).toNat = shape.frameBase + (shape.frameBytes + T) := by
        rw [hR, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hLR' := hLR (F₁ RRES) fun _ => hRn
      rw [← hws] at hLR' hback
      have AN := hS (args.denote env) (argWords F₁ ps 0) (F₁ RRES) h₁ w (by rw [hws]; exact hold)
        H.safe.2.1.1 H.safe.2.1.2 H.notHalted hLR'.1
      rw [hO, ← sigOps_eval] at AN
      refine MSimAt.hook_step (r₂ := k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
          (.cons O.1.1 (args.writeBack env O.1.2)) O.2) hh hhk H.notHalted AN.pre AN.cost
        (fun hx => by
          rw [AN.world] at hx ⊢; exact exec_halted run.oracle run.costModel k _ _ hx cs.halts)
        (fun hx a ha hl => AN.keeps hx a (hl.lt64 H.sep) (hLR'.2 a (hprot a ha).1 (hprot a ha).2))
        (fun hx => hwB _ _ (hlen _ _ (AN.result hx)))
        (fun hx x hx' _ => hwF _ _ (hlen _ _ (AN.result hx)) x hx') fun hx => ?_
      have hl2 := hlen _ _ (AN.result hx)
      have hret := AN.result hx
      have hwb := hback (F₁ RRES) _ (fun _ => hRn) (fun a ha hn => AN.keeps hx a ha hn) (AN.outs hx)
      simp only [SigRetAt, hrp, ite_true, hRn] at hret
      have hB : (F₁.writes REXT _) BP = f BP := (hwB _ _ hl2).trans (by
        rw [← hF₁, Frame.set_ne _ _ (by decide)]; exact pass.basePtr)
      have hF₁x : ∀ x, FR ≤ x → F₁ x = f x := fun x hx => by
        rw [← hF₁, Frame.set_ne _ _ (by simp only [RRES, RY, FR] at hx ⊢; omega)]
        exact pass.runs.keep x hx
      have hF' := fun x (hx : FR ≤ x) => (hwF _ _ hl2 x hx).trans (hF₁x x hx)
      rw [AN.world] at hx ⊢
      exact callRef_cont H A ihk hna (T := T) (by omega) hB hF' hwb hret.2 hsk hx kk _
    all_goals simp only [Exp.exec, Tick.cost, RArgs.cost, Tl.hb_up, hO]
    omega

end

end Millipede.Flat
