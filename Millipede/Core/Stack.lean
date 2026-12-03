module

public import Millipede.Core.Cost

@[expose] public section

/-!
# Stack and footprint

This file defines two static quantities computed from the syntax of a term, the stack bound and
the footprint.

The stack bound is parameterised by a `FrameModel frameModel`, which gives the bytes of stack that
an activation with `w` word slots uses. A value of at most `slotCap` words may live in frame slots,
and a larger one lives in the activation's data block. `Exp.slotWords e` is the number of word slots of a
frame that runs `e` with each small binder in its own slots, and `Exp.stackBytes frameModel e` is
the stack used by the calls inside `e` beyond that frame. `Exp.stack frameModel e` is the frame of
`e` together with its calls. Every activation is charged `scratchWords` slots on top of its value
slots. The compiler's stack theorem is stated with these definitions.

The footprint `Exp.footprint e` is the bytes of the values bound at once while `e` runs, laid out
as `Shape.size` says, along the worst path and summed along nested calls. A reference binder
counts as 16 bytes, which covers its one or two addresses.

The own data `Exp.ownData e` is the bytes of the stack block that an activation running `e` holds
for its memory-resident locals and the copies of its call arguments and results, with no callee's
data counted. `Exp.ownStackBytes frameModel e` charges each callee its frame and its whole block,
which holds the callee's entry words, its result and its own data, rounded up to whole words.
`Exp.stackOwn frameModel e` adds the activation's own frame and data, so it is the stack measure
for a layout in which every activation keeps its data in its own block.

## Theorem map

The file defines quantities and proves only small facts about them. `ctxSlotW_le_paramSlotW`
bounds a context's slots by its parameters' slots, and `ExtSig.cStack_of_cList` says that an
extern that is not a C function uses no stack below the caller's frame.
`Exp.stack_le_stackOwn` says that the measure with own data bounds the one without, from
`Exp.stackBytes_le_ownStackBytes`.
-/

namespace Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs}

/-- A frame-size model, which gives the bytes of stack used by one activation whose frame holds
`w` word slots, with the return address and alignment padding included. A frame with more slots
never needs less stack, so a bound computed from an upper bound on the slot count is sound. This
is a mix: `frame` is data and `mono` is its proof. -/
structure FrameModel where
  /-- the stack bytes of an activation with this many word slots -/
  frame : Nat → Nat
  /-- more slots never need fewer bytes -/
  mono : ∀ {a b : Nat}, a ≤ b → frame a ≤ frame b

/-! ## Frame slots -/

/-- The number of scratch slots charged to every activation on top of the slots its values need.
A compiler may keep values in memory and use a fixed set of scratch slots besides their frame
slots, and the memory lowering gives every activation exactly this many. -/
def scratchWords : Nat := 16

/-- The word slots charged to an activation whose values need `w` slots, which is `scratchWords`
more. -/
def frameWords (w : Nat) : Nat := scratchWords + w

/-- The most 8-byte words of bytes that a value kept in frame slots may have. A compiler keeps
a larger value in the activation's data block, so its binder takes no frame slot. -/
def slotCap : Nat := 4

/-- The frame slots that a binder of type `t` may take, which are its bytes in 8-byte words when
there are at most `slotCap` of them, and none otherwise. -/
def Ty.slotW (t : Ty) : Nat := if t.size ≤ 8 * slotCap then (t.size + 7) / 8 else 0

/-- The frame slots that the binders of a context may take. -/
def ctxSlotW : List Ty → Nat
  | [] => 0
  | t :: ts => t.slotW + ctxSlotW ts

@[simp] theorem ctxSlotW_nil : ctxSlotW [] = 0 := rfl
@[simp] theorem ctxSlotW_cons (t : Ty) (ts : List Ty) :
    ctxSlotW (t :: ts) = t.slotW + ctxSlotW ts := rfl

/-- The frame slots that a parameter of type `t` may take, which are those of a binder of type
`t` and at least one, so a parameter passed by reference always has a slot for its address. -/
def Ty.paramW (t : Ty) : Nat := max 1 t.slotW

/-- The frame slots that the parameters of a callee may take. -/
def paramSlotW : List Ty → Nat
  | [] => 0
  | t :: ts => t.paramW + paramSlotW ts

@[simp] theorem paramSlotW_nil : paramSlotW [] = 0 := rfl
@[simp] theorem paramSlotW_cons (t : Ty) (ts : List Ty) :
    paramSlotW (t :: ts) = t.paramW + paramSlotW ts := rfl

theorem ctxSlotW_le_paramSlotW : ∀ ps : List Ty, ctxSlotW ps ≤ paramSlotW ps
  | [] => Nat.le_refl _
  | t :: ts => by
    have := ctxSlotW_le_paramSlotW ts
    simp only [ctxSlotW_cons, paramSlotW_cons, Ty.paramW]; omega

/-- The word slots, beyond the scratch slots, that a frame needs to run `e` when each small
binder has its own slots. The binders counted are those of a `let`, of the arms of a `match` or
`case`, of the continuations of `take` and `extMut`, and a loop's accumulator and counter, each
with `Ty.slotW` slots. Binders in sequence reuse the same slots, so the count is that of the
deepest chain of nested binders. Intermediate results live in the scratch slots, and every other
value lives in the activation's data block. Callee bodies are excluded, because they run in their own
frames. -/
def Exp.slotWords : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ (s := s) e₁ e₂ => max e₁.slotWords (s.slotW + e₂.slotWords)
  | _, _, .ite _ e₁ e₂ => max e₁.slotWords e₂.slotWords
  | _, _, .prim _ _ => 0
  | _, _, .callB _ _ _ => 0
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ (ε := ε) (α := α) _ eE eO => max (ε.slotW + eE.slotWords) (α.slotW + eO.slotWords)
  | _, _, .ext _ _ => 0
  | _, _, .extMut _ _ k => 1 + k.slotWords
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.slotWords
  | _, _, .case (p := pt) (q := qt) _ _ eP eQ => max (pt.slotW + eP.slotWords) (qt.slotW + eQ.slotWords)
  | _, _, .put _ _ _ k => k.slotWords
  | _, _, .take (t := t) (dflt := _) _ _ k => t.slotW + k.slotWords
  | _, _, .borrowShr _ body k => max body.slotWords k.slotWords
  | _, _, .borrowMut _ body k => max body.slotWords k.slotWords
  | _, _, .borrowMut2 _ body k => max body.slotWords k.slotWords
  | _, _, .callRefB _ _ _ _ k => k.slotWords
  | _, _, .call _ _ => 0
  | _, _, .callRef _ _ k => k.slotWords
  | _, _, .guard _ => 0
  | _, _, .loop (s := s) _ _ _ c body k =>
    s.slotW + max (1 + max (max 1 c.slotWords) (max s.slotW body.slotWords)) k.slotWords

/-- The word slots of the frame of a callee with parameters `ps`, result `r` and body `body`:
the slots of its parameters, and then its small result or its binders, whichever needs more, and
at least one slot, which holds the address of a result returned in memory when it arrives. -/
def calleeWords {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r) : Nat :=
  paramSlotW ps + max 1 (max r.slotW body.slotWords)

/-! ## Stack -/

/-- The stack bytes used by the calls inside `e` beyond the frame that runs `e`, which is the
maximum over call sites of the callee's frame plus its own calls. A call by name counts nothing,
because its callee's body is in the library rather than in `e`. A call of a C function counts the
stack it declares, and a system call counts nothing. -/
def Exp.stackBytes (frameModel : FrameModel) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ e₁ e₂ => max (e₁.stackBytes frameModel) (e₂.stackBytes frameModel)
  | _, _, .ite _ e₁ e₂ => max (e₁.stackBytes frameModel) (e₂.stackBytes frameModel)
  | _, _, .prim _ _ => 0
  | _, _, .callB _ body _ =>
    frameModel.frame (frameWords (calleeWords body)) + body.stackBytes frameModel
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ _ eE eO => max (eE.stackBytes frameModel) (eO.stackBytes frameModel)
  | _, _, .ext sig _ => sig.cStack
  | _, _, .extMut sig _ k => max sig.cStack (k.stackBytes frameModel)
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.stackBytes frameModel
  | _, _, .case _ _ eP eQ => max (eP.stackBytes frameModel) (eQ.stackBytes frameModel)
  | _, _, .put _ _ _ k => k.stackBytes frameModel
  | _, _, .take (dflt := _) _ _ k => k.stackBytes frameModel
  | _, _, .borrowShr _ body k => max (body.stackBytes frameModel) (k.stackBytes frameModel)
  | _, _, .borrowMut _ body k => max (body.stackBytes frameModel) (k.stackBytes frameModel)
  | _, _, .borrowMut2 _ body k => max (body.stackBytes frameModel) (k.stackBytes frameModel)
  | _, _, .callRefB _ _ body _ k =>
    max (frameModel.frame (frameWords (calleeWords body)) + body.stackBytes frameModel) (k.stackBytes frameModel)
  | _, _, .call _ _ => 0
  | _, _, .callRef _ _ k => k.stackBytes frameModel
  | _, _, .guard _ => 0
  | _, _, .loop _ _ _ c body k => max (max (c.stackBytes frameModel) (body.stackBytes frameModel)) (k.stackBytes frameModel)

/-- The static stack measure, which is the frame that runs `e`, holding its context and its
slots, plus the calls inside it. -/
def Exp.stack {varTypes : List Ty} {t : Ty} (frameModel : FrameModel) (e : Exp fnSigs varTypes t) : Nat :=
  frameModel.frame (frameWords (ctxSlotW varTypes + e.slotWords)) + e.stackBytes frameModel

/-- The C functions that `e` calls, each with what the program assumes about it, once per call
site. -/
def Exp.cExts : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → List (String × CExt)
  | _, _, .let_ e₁ e₂ => e₁.cExts ++ e₂.cExts
  | _, _, .ite _ e₁ e₂ => e₁.cExts ++ e₂.cExts
  | _, _, .callB _ body _ => body.cExts
  | _, _, .match_ _ eE eO => eE.cExts ++ eO.cExts
  | _, _, .ext sig _ => sig.cList
  | _, _, .extMut sig _ k => sig.cList ++ k.cExts
  | _, _, .assign _ _ k => k.cExts
  | _, _, .case _ _ eP eQ => eP.cExts ++ eQ.cExts
  | _, _, .put _ _ _ k => k.cExts
  | _, _, .take (dflt := _) _ _ k => k.cExts
  | _, _, .borrowShr _ body k => body.cExts ++ k.cExts
  | _, _, .borrowMut _ body k => body.cExts ++ k.cExts
  | _, _, .borrowMut2 _ body k => body.cExts ++ k.cExts
  | _, _, .callRefB _ _ body _ k => body.cExts ++ k.cExts
  | _, _, .callRef _ _ k => k.cExts
  | _, _, .loop _ _ _ c body k => c.cExts ++ body.cExts ++ k.cExts
  | _, _, _ => []

/-- A call of an extern that is not a C function uses no stack below the caller's frame. -/
theorem ExtSig.cStack_of_cList {sig : ExtSig} (h : sig.cList = []) : sig.cStack = 0 := by
  unfold ExtSig.cList at h; unfold ExtSig.cStack; split <;> simp_all

/-! ## Footprint -/

/-- The bytes that a binder of type `t` and mode `m` occupies. An owned binder holds the value,
and a reference holds one or two addresses, counted as 16 bytes either way. -/
def Mode.bytes (m : Mode) (t : Ty) : Nat :=
  match m with
  | .own => t.size
  | _ => 16

/-- The bytes of a callee's parameters, by argument mode. -/
def RArgs.bytes {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Nat
  | _, _, .nil => 0
  | _, _, .own (t := t) _ as => t.size + as.bytes
  | _, _, .shr (t := t) _ as => Mode.bytes .shr t + as.bytes
  | _, _, .mut (t := t) _ as => Mode.bytes .mut t + as.bytes

/-- The bytes that a reference callee reserves for its parameters: a word for an owned parameter,
its value or the address of the caller's copy, and one or two addresses, counted as 16 bytes,
for a reference. -/
def RArgs.ptrBytes {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Nat
  | _, _, .nil => 0
  | _, _, .own _ as => 8 + as.ptrBytes
  | _, _, .shr _ as => 16 + as.ptrBytes
  | _, _, .mut _ as => 16 + as.ptrBytes

/-- The bytes of the values in a context, all owned. -/
def ctxBytes : List Ty → Nat
  | [] => 0
  | t :: ts => t.size + ctxBytes ts

/-- The static footprint in bytes, which counts the values bound at once while `e` runs, along
the worst path and with nested calls included. -/
def Exp.footprint : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ (s := s) e₁ e₂ => max e₁.footprint (s.size + e₂.footprint)
  | _, _, .ite _ e₁ e₂ => max e₁.footprint e₂.footprint
  | _, _, .prim _ _ => 0
  | _, _, .callB (ps := ps) _ body _ => ctxBytes ps + body.footprint
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ (ε := ε) (α := α) _ eE eO => max (ε.size + eE.footprint) (α.size + eO.footprint)
  | _, _, .ext _ _ => 0
  | _, _, .extMut _ _ k => Ty.u64.size + k.footprint
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.footprint
  | _, _, .case (p := pt) (q := qt) _ _ eP eQ =>
    max (pt.size + eP.footprint) (qt.size + eQ.footprint)
  | _, _, .put _ _ _ k => k.footprint
  | _, _, .take (t := t) (dflt := _) _ _ k => t.size + k.footprint
  | _, _, .borrowShr (t := t) (u := u) _ body k =>
    max (Mode.bytes .shr t + body.footprint) (u.size + k.footprint)
  | _, _, .borrowMut (t := t) (u := u) _ body k =>
    max (Mode.bytes .mut t + body.footprint) (u.size + k.footprint)
  | _, _, .borrowMut2 (t := t) (u := u) _ body k =>
    max (Mode.bytes .mut t + body.footprint) (u.size + k.footprint)
  | _, _, .callRefB (r := r) _ _ body args k => max (args.bytes + body.footprint) (r.size + k.footprint)
  | _, _, .call (ps := ps) _ _ => ctxBytes ps
  | _, _, .callRef (r := r) _ args k => max args.bytes (r.size + k.footprint)
  | _, _, .guard _ => 0
  | _, _, .loop (s := s) _ _ _ c body k =>
    max (Ty.usize.size + s.size + max c.footprint body.footprint) (s.size + k.footprint)

/-! ## Own data -/

/-- The bytes of an activation's own data block when `e` runs: the memory-resident locals and the
temporaries of its calls, along the worst path, with no callee's body counted. A call counts the
copies of its arguments and the buffer of its result, and a borrow counts the 16 bytes that hold
one or two addresses. Each activation's stack block holds its own data, so a callee's block is
counted by the stack measure `Exp.ownStackBytes` instead. -/
def Exp.ownData : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ (s := s) e₁ e₂ => s.size + max e₁.ownData e₂.ownData
  | _, _, .ite _ e₁ e₂ => max e₁.ownData e₂.ownData
  | _, _, .prim _ _ => 0
  | _, _, .callB (ps := ps) (r := r) _ _ _ => ctxBytes ps + r.size
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ (ε := ε) (α := α) _ eE eO =>
    (Ty.result ε α).size + max (ε.size + eE.ownData) (α.size + eO.ownData)
  | _, _, .ext _ _ => 0
  | _, _, .extMut _ _ k => 8 + k.ownData
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign (t := t) _ _ k => max t.size k.ownData
  | _, _, .case (t := t) (p := pt) (q := qt) _ _ eP eQ =>
    t.size + max (pt.size + eP.ownData) (qt.size + eQ.ownData)
  | _, _, .put (t := t) _ _ _ k => max t.size k.ownData
  | _, _, .take (t := t) (dflt := _) _ _ k => t.size + k.ownData
  | _, _, .borrowShr (u := u) _ body k => 16 + u.size + max body.ownData k.ownData
  | _, _, .borrowMut (u := u) _ body k => 16 + u.size + max body.ownData k.ownData
  | _, _, .borrowMut2 (u := u) _ body k => 16 + u.size + max body.ownData k.ownData
  | _, _, .callRefB (r := r) _ _ _ args k => args.bytes + r.size + k.ownData
  | _, _, .call (ps := ps) (r := r) _ _ => ctxBytes ps + r.size
  | _, _, .callRef (r := r) _ args k => args.bytes + r.size + k.ownData
  | _, _, .guard _ => 0
  | _, _, .loop (s := s) _ _ _ c body k =>
    s.size + max (17 + s.size + max c.ownData body.ownData) k.ownData

/-- The stack bytes used by the calls inside `e` beyond the frame and own data of the activation
that runs `e`, when each activation's block holds its own data. It is `Exp.stackBytes` with each
inline callee's block added to its frame. A plain call's block holds a word for each parameter, a
word for the address of the result, the result and the callee's own data. A reference call's block
holds a word for each owned parameter and at most two for each reference, at most
`RArgs.ptrBytes`, a word for the address of the result, the result and the callee's own data. Each block
is rounded up to whole words, as the lowering allocates it. -/
def Exp.ownStackBytes (frameModel : FrameModel) :
    {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ e₁ e₂ => max (e₁.ownStackBytes frameModel) (e₂.ownStackBytes frameModel)
  | _, _, .ite _ e₁ e₂ => max (e₁.ownStackBytes frameModel) (e₂.ownStackBytes frameModel)
  | _, _, .prim _ _ => 0
  | _, _, .callB (ps := ps) (r := r) _ body _ =>
    frameModel.frame (frameWords (calleeWords body)) +
      8 * ((8 * ps.length + 8 + r.size + body.ownData + 7) / 8) + body.ownStackBytes frameModel
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ _ eE eO => max (eE.ownStackBytes frameModel) (eO.ownStackBytes frameModel)
  | _, _, .ext sig _ => sig.cStack
  | _, _, .extMut sig _ k => max sig.cStack (k.ownStackBytes frameModel)
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.ownStackBytes frameModel
  | _, _, .case _ _ eP eQ => max (eP.ownStackBytes frameModel) (eQ.ownStackBytes frameModel)
  | _, _, .put _ _ _ k => k.ownStackBytes frameModel
  | _, _, .take (dflt := _) _ _ k => k.ownStackBytes frameModel
  | _, _, .borrowShr _ body k => max (body.ownStackBytes frameModel) (k.ownStackBytes frameModel)
  | _, _, .borrowMut _ body k => max (body.ownStackBytes frameModel) (k.ownStackBytes frameModel)
  | _, _, .borrowMut2 _ body k => max (body.ownStackBytes frameModel) (k.ownStackBytes frameModel)
  | _, _, .callRefB (r := r) _ _ body args k =>
    max (frameModel.frame (frameWords (calleeWords body)) +
        8 * ((args.ptrBytes + 8 + r.size + body.ownData + 7) / 8) + body.ownStackBytes frameModel)
      (k.ownStackBytes frameModel)
  | _, _, .call _ _ => 0
  | _, _, .callRef _ _ k => k.ownStackBytes frameModel
  | _, _, .guard _ => 0
  | _, _, .loop _ _ _ c body k =>
    max (max (c.ownStackBytes frameModel) (body.ownStackBytes frameModel))
      (k.ownStackBytes frameModel)

/-- The static stack measure when each activation's block holds its own data: the frame that runs
`e`, its own data, and the calls inside it with their frames and own data. -/
def Exp.stackOwn {varTypes : List Ty} {t : Ty} (frameModel : FrameModel)
    (e : Exp fnSigs varTypes t) : Nat :=
  frameModel.frame (frameWords (ctxSlotW varTypes + e.slotWords)) + e.ownData +
    e.ownStackBytes frameModel

/-- The callees' stack with own data is at least their stack without it, because the two measures
recurse alike and the first adds each callee's own data. -/
theorem Exp.stackBytes_le_ownStackBytes (frameModel : FrameModel) :
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t),
      e.stackBytes frameModel ≤ e.ownStackBytes frameModel := by
  intro varTypes t e
  induction e <;> simp only [Exp.stackBytes, Exp.ownStackBytes] <;> omega

/-- The stack measure with own data bounds the stack measure without it. -/
theorem Exp.stack_le_stackOwn {varTypes : List Ty} {t : Ty} (frameModel : FrameModel)
    (e : Exp fnSigs varTypes t) : e.stack frameModel ≤ e.stackOwn frameModel := by
  have := e.stackBytes_le_ownStackBytes frameModel
  simp only [Exp.stack, Exp.stackOwn]; omega

end Millipede
