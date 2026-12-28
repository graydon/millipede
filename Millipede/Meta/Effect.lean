module

public import Millipede.Meta.Loop
public import Millipede.Meta.Trace
public import Millipede.Core.ExternBytes
public import Millipede.Meta.SliceOps

/-!
# The normal forms of effectful functions

A function that calls an extern, directly or through a callee, is effectful: what it gives back
depends on the oracle's answers and on its callees' meanings, not only on its arguments. Its
normal form `f ctx world xs` takes the context of a Core run, `ctx`, whose environment holds the
callees' meanings and whose oracle answers the externs, and the world before the call. It gives
back what the pure normal form gives, with the world after the call as the last component.

The normal form makes each call of an extern or of an effectful function with `Effect.call`,
which is Core's own `Ctx.call` with what it gives back read as Lean values. So the normal form
never reads a callee's body: a call of a Millipede function `g` is the meaning `ctx.env` gives
`g`'s symbol, which the proofs know only through `g`'s contract, and a call of an extern is the
oracle's answer. Reading what a call gives back picks Lean values whose encodings are its values,
which exist whenever the callee meets its contract, and are unique because encodings are
injective on the types of what effectful functions give back (`Effect.Exact`).

`Effect.spec` is the Core contract of an effectful function, which the caller's proofs read at a
call by `Effect.call_spec`: the precondition holds of the encodings of Lean arguments, and what
the call gives back encodes Lean values that meet the postcondition, with a world that extends
the one before the call by the events the postcondition names.

An extern's contract is an assumption about the world, since the oracle may answer anything.
`Effect.Answers` states it of one event, and `answers_of_called` gives it to the result of a call
whose event meets it, which the extern's triple reads. `ReactorTraces` states the obligations of a
program's trace invariant over the contracts of `init` and `step`, under the externs'
assumptions.
-/

namespace Millipede.Effect

open Millipede.Core

/-- A call of `callee` in an effectful normal form, against the context `ctx` from `world`: Core's
call of the encoded arguments `args`, with its result and final values read back as a Lean value
whose encoding `enc` gives them, and the world after the call. It is `none` where Core's call is
stuck or gives back values that encode no Lean value. -/
@[expose] public noncomputable def call {β : Type} (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Val)
    (world : World) (enc : β → Val × List Val) : Option (β × World) :=
  match ctx.call callee sig args world with
  | some r =>
    haveI := Classical.propDecidable
    if h : ∃ b, enc b = (r.result, r.finals) then some (Classical.choose h, r.world) else none
  | none => none

/-- What a call that gives back `v` in a normal form is in Core: the call of the same arguments,
which gives back the encoding of `v` and its world. The proofs of `f.denote_eq` read each call of
the normal form with it. -/
public theorem call_some {β : Type} {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Val}
    {world : World} {enc : β → Val × List Val} {v : β × World}
    (h : call ctx callee sig args world enc = some v) :
    ctx.call callee sig args world = some ⟨(enc v.1).1, (enc v.1).2, v.2⟩ := by
  unfold call at h
  split at h
  · rename_i r hr
    split at h
    · rename_i found
      cases h
      have spec := Classical.choose_spec found
      rw [hr, spec]
    · cases h
  · cases h

/-- An encoding that is injective: two values with the same encoding are equal. A caller reads
the postcondition of an effectful callee of the value it gets back through it. -/
@[expose] public def Exact {β : Type} (enc : β → Val × List Val) : Prop :=
  ∀ a b, enc a = enc b → a = b

/-- A call whose Core call gives back the encoding of `b` gives back `b`, when the encoding is
exact. -/
public theorem call_of_core {β : Type} {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Val}
    {world world' : World} {enc : β → Val × List Val} {b : β} (exact : Exact enc)
    (h : ctx.call callee sig args world = some ⟨(enc b).1, (enc b).2, world'⟩) :
    call ctx callee sig args world enc = some (b, world') := by
  have found : ∃ b', enc b' = ((enc b).1, (enc b).2) := ⟨b, rfl⟩
  simp only [call, h, found, dite_true, Option.some.injEq, Prod.mk.injEq, and_true]
  exact exact _ _ (Classical.choose_spec found)

/-- The Core contract of an effectful function. Its arguments are the encodings `vals xs` of Lean
arguments `xs` that meet `pre`. For all such `xs`, what a call gives back is the encoding `enc b`
of a Lean value `b`, with a world that extends the one before the call by `events`, and `post`
holds of the width, `xs`, `b`, the world before the call and `events`. This is proof-only. -/
@[expose] public def spec {α β : Type} (sig : Sig) (vals : α → List Val) (pre : α → Prop) (enc : β → Val × List Val)
    (post : Width → α → β → World → List Event → Prop) : Spec
    where
  sig := sig
  contract :=
    { «requires» := fun _ args => ∃ xs, args = vals xs ∧ pre xs
      «ensures» := fun width args world r =>
        ∀ xs,
          args = vals xs →
            pre xs →
            ∃ b events,
              enc b = (r.result, r.finals) ∧
                r.world = world ++ events ∧ post width xs b world events }

/-- A call of a function whose meaning meets an effectful contract, on encoded arguments that the
signature admits and that meet the precondition, gives back a Lean value and a world after the
call that meet the postcondition, and what it gives back fits the signature. -/
public theorem call_spec {α β : Type} {ctx : Ctx} {sym : String} {sig : Sig} {vals : α → List Val}
    {pre : α → Prop} {enc : β → Val × List Val} {post : Width → α → β → World → List Event → Prop}
    (holds : (spec sig vals pre enc post).Holds ctx.width (ctx.env sym)) (exact : Exact enc)
    (xs : α) (world : World) (admits : sig.admitsArgs ctx.width (vals xs) = true) (hpre : pre xs) :
    ∃ b events,
      call ctx (.fn sym) sig (vals xs) world enc = some (b, world ++ events) ∧
        post ctx.width xs b world events ∧
        sig.admitsResult ctx.width (vals xs) ⟨(enc b).1, (enc b).2, world ++ events⟩ = true := by
  obtain ⟨r, hr, fits, ens⟩ := holds (vals xs) world admits ⟨xs, rfl, hpre⟩
  obtain ⟨b, events, henc, hworld, hpost⟩ := ens xs rfl hpre
  refine ⟨b, events, call_of_core exact ?_, hpost, ?_⟩
  · rw [Ctx.call, hr, henc, ← hworld]
  · rw [henc, ← hworld]
    exact fits

/-- An extern's result of type `Unit` is `()`, whatever the answer. -/
public theorem externResult_unit (width : Width) (answer : ExternAnswer) (rest : List UInt8) :
    externResult width .unit answer rest = some .unit := by
  simp [externResult, Ty.size, Ty.shape, Ty.ofBytes?, Ty.decode, Ty.encode, Memory.natBytes]

/-- A number is the number of a word exactly when it is below `2^64`. -/
public theorem exists_toNat_u64 {n : Nat} : (∃ x : UInt64, x.toNat = n) ↔ n < 2 ^ 64 :=
  ⟨fun ⟨x, h⟩ => h ▸ x.toNat_lt, fun h => ⟨UInt64.ofNat n, by simp [Nat.mod_eq_of_lt h]⟩⟩

/-- A number is the number of an `Int64`, its bits, exactly when it is below `2^64`. -/
public theorem exists_toNat_i64 {n : Nat} : (∃ x : Int64, x.toBitVec.toNat = n) ↔ n < 2 ^ 64 :=
  ⟨fun ⟨x, h⟩ => h ▸ x.toBitVec.isLt, fun h =>
    ⟨Int64.ofNat n, by rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]⟩⟩

/-- A number is the number of an `Int64` exactly when it is below `2^64`. -/
public theorem exists_eq_toNat_i64 {n : Nat} : (∃ x : Int64, n = x.toBitVec.toNat) ↔ n < 2 ^ 64 := by
  rw [← exists_toNat_i64]; exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩

/-- A number is the number of a word exactly when it is below `2^64`, and that word is the
number's. -/
public theorem exists_eq_toNat_u64_and {n : Nat} {P : UInt64 → Prop} :
    (∃ x : UInt64, n = x.toNat ∧ P x) ↔ n < 2 ^ 64 ∧ P (UInt64.ofNat n) := by
  constructor
  · rintro ⟨x, rfl, p⟩
    exact ⟨x.toNat_lt, by simpa using p⟩
  · rintro ⟨lt, p⟩
    exact ⟨UInt64.ofNat n, by simp [Nat.mod_eq_of_lt lt], p⟩

/-- A number is the number of a word exactly when it is below `2^64`. -/
public theorem exists_eq_toNat_u64 {n : Nat} : (∃ x : UInt64, n = x.toNat) ↔ n < 2 ^ 64 := by
  simpa using exists_eq_toNat_u64_and (n := n) (P := fun _ => True)

/-- A number below `2^32` is below the size of a word of every target. -/
public theorem lt_pow_bits (width : Width) {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ width.bits := by
  rcases width.valid with hw | hw <;> rw [hw] <;> omega

/-- The size of a word of every target is at least `2^32`, which `grind` reads at each word size it
meets, so that an offset no larger than a slice's length is a word. -/
public theorem pow_bits_ge (width : Width) : 2 ^ 32 ≤ 2 ^ width.bits := by
  rcases width.valid with hw | hw <;> rw [hw] <;> decide

/-- A number is the number of a byte exactly when it is below `2^8`. -/
public theorem exists_toNat_u8 {n : Nat} : (∃ x : UInt8, x.toNat = n) ↔ n < 2 ^ 8 :=
  ⟨fun ⟨x, h⟩ => h ▸ x.toNat_lt, fun h => ⟨UInt8.ofNat n, by simp [Nat.mod_eq_of_lt h]⟩⟩

open Std.WP in
/-- `call_spec` as a triple with the fit of what the call gives back, which `vcgen` uses at each
call of the function in a caller's normal form when it passes a value the call gave back to
another call, as `Data.Admitted` of each such value. -/
public theorem call_triple_admits {α β : Type} {ctx : Ctx} {sym : String} {sig : Sig} {vals : α → List Val}
    {pre : α → Prop} {enc : β → Val × List Val} {post : Width → α → β → World → List Event → Prop}
    (holds : (spec sig vals pre enc post).Holds ctx.width (ctx.env sym)) (exact : Exact enc)
    (xs : α) (world : World) :
    Std.WP.Triple (call ctx (.fn sym) sig (vals xs) world enc)
      (pre xs ∧ sig.admitsArgs ctx.width (vals xs) = true)
      (fun v =>
        (∃ events, v.2 = world ++ events ∧ post ctx.width xs v.1 world events) ∧
          sig.admitsResult ctx.width (vals xs) ⟨(enc v.1).1, (enc v.1).2, v.2⟩ = true)
      Lean.Order.bot := by
  apply Std.WP.Triple.intro
  intro ⟨hpre, admits⟩
  obtain ⟨b, events, h, hpost, fits⟩ := call_spec holds exact xs world admits hpre
  rw [h]
  exact ⟨⟨events, rfl, hpost⟩, fits⟩

open Std.WP in
/-- A triple with a stronger precondition and a weaker postcondition. -/
public theorem triple_weaken {β : Type} {x : Option β} {pre pre' : Prop} {post post' : β → Prop}
    (h : Std.WP.Triple x pre post Lean.Order.bot) (stronger : pre' → pre)
    (weaker : ∀ v, post v → post' v) : Std.WP.Triple x pre' post' Lean.Order.bot := by
  apply Std.WP.Triple.intro
  intro hpre
  obtain ⟨v, hv, hpost⟩ := Triple.option_some h (stronger hpre)
  rw [hv]
  exact weaker v hpost

open Std.WP in
/-- `call_spec` as a triple, which `vcgen` uses at each call of the function in a caller's normal
form. -/
public theorem call_triple {α β : Type} {ctx : Ctx} {sym : String} {sig : Sig} {vals : α → List Val}
    {pre : α → Prop} {enc : β → Val × List Val} {post : Width → α → β → World → List Event → Prop}
    (holds : (spec sig vals pre enc post).Holds ctx.width (ctx.env sym)) (exact : Exact enc)
    (xs : α) (world : World) :
    Std.WP.Triple (call ctx (.fn sym) sig (vals xs) world enc)
      (pre xs ∧ sig.admitsArgs ctx.width (vals xs) = true)
      (fun v => ∃ events, v.2 = world ++ events ∧ post ctx.width xs v.1 world events)
      Lean.Order.bot :=
  triple_weaken (call_triple_admits holds exact xs world) id fun _ h => h.1

open Std.WP in
/-- A call of an extern, which the callee `callee` names as `name`, in a normal form: when Core's
call of the extern gives back values that encode a Lean value, the normal form's call gives back
such a value and the world after the call. `vcgen` uses it at each call of an extern, and the
evaluation of the extern call by `simp` proves the precondition and reads the postcondition. -/
public theorem extern_triple {β : Type} {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Val}
    {world : World} {enc : β → Val × List Val} (name : ExternName)
    (named : ∀ args world, ctx.call callee sig args world = ctx.callExtern name sig args world) :
    Std.WP.Triple (call ctx callee sig args world enc)
      (∃ r, ctx.callExtern name sig args world = some r ∧ ∃ b, enc b = (r.result, r.finals))
      (fun v =>
        ∃ r,
          ctx.callExtern name sig args world = some r ∧
            enc v.1 = (r.result, r.finals) ∧ v.2 = r.world)
      Lean.Order.bot := by
  apply Std.WP.Triple.intro
  rintro ⟨r, hr, found⟩
  have hcall : ctx.call callee sig args world = some r := by rw [named, hr]
  have : call ctx callee sig args world enc = some (Classical.choose found, r.world) := by
    simp only [call, hcall, found, dite_true]
  rw [this]
  exact ⟨r, hr, Classical.choose_spec found, rfl⟩

/-- What follows a join from the world `w` whose branches `x` give back the world first: `k` of
the world and the rest of the result. -/
@[expose] public def bindJoin {α β : Type} (_w : World) (x : Option (World × α)) (k : World → α → Option β) :
    Option β :=
  x >>= fun r => k r.1 r.2

open Std.WP in
/-- The triple of an effectful function's postcondition, which says that the world after the call
extends the one before by events that meet `ensures`, and a clause that every result meets where
the precondition holds, give the triple of the postcondition conjoined with the clause. `mp def`
proves the specification of a function that publishes `keeps` or is marked `atomic` this way, so
the automation or `mp prove` proves the `ensures` clause alone. -/
public theorem post_and {α : Type} {x : Option α} {pre : Prop} {world : World} {worldOf : α → World}
    {ensures : α → List Event → Prop} {clause : α → Prop}
    (hensures :
      Std.WP.Triple x pre (fun r => ∃ events, worldOf r = world ++ events ∧ ensures r events)
        Lean.Order.bot)
    (hclause : pre → ∀ r, x = some r → clause r) :
    Std.WP.Triple x pre
      (fun r => ∃ events, worldOf r = world ++ events ∧ (ensures r events ∧ clause r))
      Lean.Order.bot := by
  refine ⟨fun hpre => ?_⟩
  obtain ⟨r, rfl, events, hw, hens⟩ := Triple.option_some hensures hpre
  exact ⟨events, hw, hens, hclause hpre r rfl⟩

/-- The values of a run of bytes are their `Core.byteVal`s, which the lemmas of
`Core/ExternBytes.lean` read. The triple of an extern that moves bytes rewrites with it. -/
public theorem map_toVal_u8 (bytes : List UInt8) : bytes.map Data.toVal = bytes.map Core.byteVal :=
  rfl

/-- A slice holds a list exactly when the list is no longer than a size counts. -/
@[simp]
public theorem exists_slice_toList {α : Type} {l : List α} :
    (∃ s : Millipede.Slice α, s.toList = l) ↔ l.length ≤ Millipede.sizeMax :=
  ⟨fun ⟨s, same⟩ => same ▸ s.bounded, fun bounded => ⟨⟨l, bounded⟩, rfl⟩⟩

/-- A slice of values of a type that fits is admitted as what a call passes for a slice of that
type, whatever computed it, which the automation rewrites with before it unfolds
`Ty.admitsPassed`, as it does with `Data.admits_of_fits`. -/
public theorem admitsPassed_slice {α : Type} [Data α] [Data.Fits α] {width : Width} {exclusive : Bool}
    {ty : Ty} (s : Millipede.Slice α) (same : Data.ty α = ty) :
    (Ty.slice exclusive ty).admitsPassed width (Data.toVal s) = true := by
  subst same
  simp [Ty.admitsPassed, Data.Fits.fits]

/-! ## Extern contracts -/

/-- An extern call appends one event, the call of its name with the words of the passed values,
answered by the oracle. -/
public theorem callExtern_answered {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    ∃ (params : List ExternParam) (bytesIn : List UInt8) (rest : List UInt8),
      externParams ctx.width sig.params passed = some params ∧
        r.world =
          world ++
            [⟨⟨name, params.flatMap (·.words), bytesIn⟩,
                ctx.oracle world ⟨name, params.flatMap (·.words), bytesIn⟩⟩] ∧
        externResult ctx.width sig.result
            (ctx.oracle world ⟨name, params.flatMap (·.words), bytesIn⟩) rest =
          some r.result := by
  unfold Ctx.callExtern at h
  cases name <;> simp only [Bool.true_or, Bool.false_or] at h <;> (repeat' split at h) <;>
    first
    | (obtain rfl := Option.some.inj h; exact ⟨_, _, _, by assumption, rfl, by assumption⟩)
    | cases h

/-- The event `e` answers as the contract `post` of the extern `name` says: when `e` is a call of
`name`, then at every width at which the values `passed` cross the call as `e`'s words and the
answer reads as the result `b`, `post passed b` holds. This is the assumption about the world that
an extern contract states, and it is proof-only. Its result is a word, a byte or `()`, which reads
the same at every width, and the words of scalar arguments either read the same at both widths or
differ in number, so the assumption is about the width the event was made at. -/
@[expose] public def Answers {β : Type} (name : ExternName) (sig : Sig) (enc : β → Val) (post : List Val → β → Prop)
    (e : Event) : Prop :=
  e.call.name = name →
    ∀ (width : Width) (passed : List Val) (params : List ExternParam) (b : β),
      externParams width sig.params passed = some params →
        e.call.args = params.flatMap (·.words) →
        (∃ rest, externResult width sig.result e.answer rest = some (enc b)) → post passed b

/-- A call of an extern gives back a result that meets the extern's contract when its event
answers as the contract says. -/
private theorem answers_of_called_aux {β : Type} {ctx : Ctx} {name : ExternName} {sig : Sig}
    {passed : List Val} {world : World} {enc : β → Val} {finals : List Val}
    {post : List Val → β → Prop} {res : β} {w' : World}
    (called :
      ∃ r,
        ctx.callExtern name sig passed world = some r ∧
          (enc res, finals) = (r.result, r.finals) ∧ w' = r.world) :
    ∀ e, w' = world ++ [e] → Answers name sig enc post e → post passed res := by
  obtain ⟨r, hr, henc, hw⟩ := called
  obtain ⟨params, bytesIn, rest, hparams, hworld, hresult⟩ := callExtern_answered hr
  intro e he answers
  have same := List.append_inj_right' (he.symm.trans (hw.trans hworld)) rfl
  simp only [List.cons.injEq, and_true] at same
  subst same
  simp only [Prod.mk.injEq] at henc
  exact answers rfl ctx.width passed params res hparams rfl ⟨rest, by rw [hresult, henc.1]⟩

/-- A call of an extern gives back a result that meets the extern's contract when its event
answers as the contract says. The triple of an extern with a contract states this, so a caller's
proof uses the contract wherever it assumes it of the call's event. -/
public theorem answers_of_called {β : Type} {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {enc : β → Val} {post : List Val → β → Prop} {v : β × World}
    (called :
      ∃ r,
        ctx.callExtern name sig passed world = some r ∧
          (enc v.1, ([] : List Val)) = (r.result, r.finals) ∧ v.2 = r.world) :
    ∀ e, v.2 = world ++ [e] → Answers name sig enc post e → post passed v.1 :=
  answers_of_called_aux called

/-- `answers_of_called` for an extern that gives back final values of exclusive slices after its
result, which the contract does not read. -/
public theorem answers_of_called_finals {β γ : Type} {ctx : Ctx} {name : ExternName} {sig : Sig}
    {passed : List Val} {world : World} {enc : β → Val} {fin : γ → List Val}
    {post : List Val → β → Prop} {v : (β × γ) × World}
    (called :
      ∃ r,
        ctx.callExtern name sig passed world = some r ∧
          (enc v.1.1, fin v.1.2) = (r.result, r.finals) ∧ v.2 = r.world) :
    ∀ e, v.2 = world ++ [e] → Answers name sig enc post e → post passed v.1.1 :=
  answers_of_called_aux called

/-! ## Reactors -/

/-- The contract of `init` or `step` over the Lean values of the root, as `mp def` states it: the
precondition `f.Pre` and the postcondition `f.Post`, over the root, the result `()`, the root's
final value, the trace before the call, the events of the call and the width. This is
proof-only. -/
public structure ReactorContract (R : Type) where
  /-- the precondition over the root -/
  pre : R → Prop
  /-- the postcondition over the root, the result, the root's final value, the trace, the events
  and the width -/
  post : R → Unit → R → World → List Event → Width → Prop

/-- The Core contract of a reactor function of signature `sig`, as `mp def` makes it for an
effectful function, `f.coreSpec`. -/
@[expose] public def ReactorContract.spec {R : Type} [Data R] (contract : ReactorContract R) (sig : Sig) : Spec :=
  Effect.spec sig (fun root => [Data.toVal root]) contract.pre
    (fun b : Unit × R => (Data.toVal b.1, [Data.toVal b.2]))
    (fun width root b trace events => contract.post root b.1 b.2 trace events width)

/-- The obligations of a program's trace invariant `inv` over its root and its trace, which
`mp program` states and the program proves: `init`, from the empty trace, establishes the
invariant, `step` preserves it, and the invariant gives `step`'s precondition, each when every
event of the call meets the assumptions `assumed` about the world. This is proof-only. -/
public structure ReactorTraces {R : Type} (init step : ReactorContract R) (assumed : Event → Prop)
    (inv : R → World → Prop) : Prop where
  /-- `init` establishes the invariant -/
  establishes :
    ∀ (width : Width) (root root' : R) (events : List Event),
      init.pre root →
        Trace.Always assumed events → init.post root () root' [] events width → inv root' events
  /-- `step` preserves the invariant -/
  preserves :
    ∀ (width : Width) (root root' : R) (trace events : List Event),
      inv root trace →
        step.pre root →
        Trace.Always assumed events →
        step.post root () root' trace events width → inv root' (trace ++ events)
  /-- the invariant gives `step`'s precondition -/
  enables : ∀ (root : R) (trace : List Event), inv root trace → step.pre root

end Millipede.Effect
