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
@[expose]
public noncomputable def call {β : Type} (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Val)
    (world : World) (enc : β → Val × List Val) : Option (β × World) :=
  match ctx.call callee sig args world with
  | some r =>
    haveI := Classical.propDecidable
    if h : ∃ b, enc b = (r.result, r.finals) then some (Classical.choose h, r.world) else none
  | none => none

/-- What a call that gives back `v` in a normal form is in Core: the call of the same arguments,
which gives back the encoding of `v` and its world. The proofs of `f.denote_eq` read each call of
the normal form with it. -/
-- readability-allow: binders (public API consumed by Millipede/Translate/Sound.lean)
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
@[expose]
public def Exact {β : Type} (enc : β → Val × List Val) : Prop :=
  ∀ a b, enc a = enc b → a = b

/-- Inputs of one Core call in an effectful normal form. This is data. -/
public structure CoreCall (β : Type) where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the callee being invoked -/
  callee : Callee
  /-- the callee's Core signature -/
  sig : Sig
  /-- the encoded Core argument values -/
  args : List Val
  /-- the world before the call -/
  world : World
  /-- encodes the Lean result and exclusive final values into Core values -/
  enc : β → Val × List Val

/-- A call whose Core call gives back the encoding of `b` gives back `b`, when the encoding is
exact. -/
public theorem call_of_core {β : Type} {c : CoreCall β} {world' : World} {b : β}
    (exact : Exact c.enc)
    (h : c.ctx.call c.callee c.sig c.args c.world = some ⟨(c.enc b).1, (c.enc b).2, world'⟩) :
    call c.ctx c.callee c.sig c.args c.world c.enc = some (b, world') := by
  have found : ∃ b', c.enc b' = ((c.enc b).1, (c.enc b).2) := ⟨b, rfl⟩
  simp only [call, h, found, dite_true, Option.some.injEq, Prod.mk.injEq, and_true]
  exact exact _ _ (Classical.choose_spec found)

/-- The Core contract of an effectful function. Its arguments are the encodings `vals xs` of Lean
arguments `xs` that meet `pre`. For all such `xs`, what a call gives back is the encoding `enc b`
of a Lean value `b`, with a world that extends the one before the call by `events`, and `post`
holds of the width, `xs`, `b`, the world before the call and `events`. This is proof-only. -/
@[expose]
public def spec {α β : Type} (sig : Sig) (vals : α → List Val) (pre : α → Prop)
    (enc : β → Val × List Val) (post : Width → α → β → World → List Event → Prop) : Spec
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

/-- Core signature, argument and result encoders, precondition, and postcondition of an effectful
function. This is data. -/
public structure FnSpec (α β : Type) where
  /-- the function's Core signature -/
  sig : Sig
  /-- encodes Lean arguments into Core argument values -/
  vals : α → List Val
  /-- Lean precondition over the arguments -/
  pre : α → Prop
  /-- encodes the Lean result and exclusive final values into Core values -/
  enc : β → Val × List Val
  /-- Lean postcondition relating width, arguments, result, prior world, and new events -/
  post : Width → α → β → World → List Event → Prop

/-- Evaluation context, callee symbol, Lean arguments, and prior world of one effectful function
call. This is data. -/
public structure FnCall (α : Type) where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the callee's symbol name -/
  sym : String
  /-- the Lean arguments passed to the call -/
  args : α
  /-- the world before the call -/
  world : World

/-- Preconditions for `call_spec`, stating that the environment's meaning satisfies `fs`, the
result encoder is injective, the encoded arguments fit `fs.sig`, and the Lean precondition holds.
This is proof-only evidence. -/
public structure CallSpecPre {α β : Type} (fs : FnSpec α β) (c : FnCall α) : Prop where
  /-- the environment's meaning for `c.sym` satisfies the Core contract -/
  holds : (spec fs.sig fs.vals fs.pre fs.enc fs.post).Holds c.ctx.width (c.ctx.env c.sym)
  /-- the result encoder is injective -/
  exact : Exact fs.enc
  /-- the encoded arguments are admitted by the signature -/
  admits : fs.sig.admitsArgs c.ctx.width (fs.vals c.args) = true
  /-- the Lean precondition holds -/
  preHolds : fs.pre c.args

/-- Result of calling an effectful function whose Core meaning satisfies `fs`, stating that the
normal-form call returns `res` with an extended world meeting `fs.post` and that the encoded
result fits `fs.sig`. This is proof-only evidence. -/
public structure CallSpecOutcome {α β : Type} (fs : FnSpec α β) (c : FnCall α) (res : β)
    (events : List Event) : Prop where
  /-- the normal-form call returns `res` and appends `events` to `c.world` -/
  called :
    call c.ctx (.fn c.sym) fs.sig (fs.vals c.args) c.world fs.enc = some (res, c.world ++ events)
  /-- the postcondition holds for `res` and `events` -/
  postHolds : fs.post c.ctx.width c.args res c.world events
  /-- the encoded return value and finals are admitted by the signature -/
  admitsResult :
    fs.sig.admitsResult c.ctx.width (fs.vals c.args)
        ⟨(fs.enc res).1, (fs.enc res).2, c.world ++ events⟩ =
      true

/-- A call of a function whose meaning meets an effectful contract, on encoded arguments that the
signature admits and that meet the precondition, gives back a Lean value and a world after the
call that meet the postcondition, and what it gives back fits the signature. -/
public theorem call_spec {α β : Type} {fs : FnSpec α β} {c : FnCall α} (pre : CallSpecPre fs c) :
    ∃ res events, CallSpecOutcome fs c res events := by
  obtain ⟨r, hr, hres⟩ := pre.holds (fs.vals c.args) c.world pre.admits ⟨c.args, rfl, pre.preHolds⟩
  have ⟨fits, ens⟩ := hres
  obtain ⟨res, events, hpost⟩ := ens c.args rfl pre.preHolds
  have ⟨henc, hworld, hpostHolds⟩ := hpost
  refine ⟨res, events, ?_⟩
  refine
    { called :=
        call_of_core (c := ⟨c.ctx, .fn c.sym, fs.sig, fs.vals c.args, c.world, fs.enc⟩) pre.exact ?_
      postHolds := hpostHolds
      admitsResult := ?_ }
  · dsimp only
    rw [Ctx.call, hr, henc, ← hworld]
  · rw [henc, ← hworld]
    exact fits

/-- An extern's result of type `Unit` is `()`, whatever the answer. -/
public theorem externResult_unit (width : Width) (answer : ExternAnswer) (rest : List UInt8) :
    externResult width .unit answer rest = some .unit := by
  simp [externResult, Ty.size, Ty.shape, Ty.ofBytes?, Ty.decode, Ty.encode, Memory.natBytes]

/-- A number is the number of a word exactly when it is below `2^64`. -/
public theorem exists_toNat_u64 {n : Nat} : (∃ x : UInt64, x.toNat = n) ↔ n < 2 ^ 64 :=
  ⟨fun ⟨x, h⟩ => by
    rw [← h]
    exact x.toNat_lt, fun h => ⟨UInt64.ofNat n, by simp [Nat.mod_eq_of_lt h]⟩⟩

/-- A number is the number of an `Int64`, its bits, exactly when it is below `2^64`. -/
public theorem exists_toNat_i64 {n : Nat} : (∃ x : Int64, x.toBitVec.toNat = n) ↔ n < 2 ^ 64 :=
  ⟨fun ⟨x, h⟩ => by
    rw [← h]
    exact x.toBitVec.isLt, fun h =>
    ⟨Int64.ofNat n, by rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]⟩⟩

/-- A number is the number of an `Int64` exactly when it is below `2^64`. -/
public theorem exists_eq_toNat_i64 {n : Nat} :
    (∃ x : Int64, n = x.toBitVec.toNat) ↔ n < 2 ^ 64 := by
  rw [← exists_toNat_i64]
  exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩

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
  ⟨fun ⟨x, h⟩ => by
    rw [← h]
    exact x.toNat_lt, fun h => ⟨UInt8.ofNat n, by simp [Nat.mod_eq_of_lt h]⟩⟩

open Std.WP in
/-- `call_spec` as a triple with the fit of what the call gives back, which `vcgen` uses at each
call of the function in a caller's normal form when it passes a value the call gave back to
another call, as `Data.Admitted` of each such value. -/
-- readability-allow: binders (vcgen call triple rule consumed by Meta/Proofs.lean)
public theorem call_triple_admits {α β : Type} {ctx : Ctx} {sym : String} {sig : Sig}
    {vals : α → List Val} {pre : α → Prop} {enc : β → Val × List Val}
    {post : Width → α → β → World → List Event → Prop}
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
  let fs : FnSpec α β := { sig, vals, pre, enc, post }
  let c : FnCall α := { ctx, sym, args := xs, world }
  obtain ⟨b, events, out⟩ := call_spec (fs := fs) (c := c) ⟨holds, exact, admits, hpre⟩
  rw [out.called]
  exact ⟨⟨events, rfl, out.postHolds⟩, out.admitsResult⟩

open Std.WP in
/-- A triple with a stronger precondition and a weaker postcondition. -/
-- readability-allow: binders (public API consumed by Meta/Proofs.lean and external proofs)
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
-- readability-allow: binders (public vcgen call triple rule consumed by external proofs with named args)
public theorem call_triple {α β : Type} {ctx : Ctx} {sym : String} {sig : Sig} {vals : α → List Val}
    {pre : α → Prop} {enc : β → Val × List Val} {post : Width → α → β → World → List Event → Prop}
    (holds : (spec sig vals pre enc post).Holds ctx.width (ctx.env sym)) (exact : Exact enc)
    (xs : α) (world : World) :
    Std.WP.Triple (call ctx (.fn sym) sig (vals xs) world enc)
      (pre xs ∧ sig.admitsArgs ctx.width (vals xs) = true)
      (fun v => ∃ events, v.2 = world ++ events ∧ post ctx.width xs v.1 world events)
      Lean.Order.bot :=
  triple_weaken (call_triple_admits holds exact xs world) id fun _ h => h.1

/-- The Core extern call returns `r`, whose result and final values encode `v.1` and whose
resulting world is `v.2`. This is proof-only evidence. -/
public structure ExternResultMatch {β : Type} (ctx : Ctx) (name : ExternName) (sig : Sig)
    (args : List Val) (world : World) (enc : β → Val × List Val) (v : β × World) (r : CallResult) :
    Prop where
  /-- the Core extern call returns `r` -/
  called : ctx.callExtern name sig args world = some r
  /-- `v.1` encodes `r`'s result and final values -/
  encoded : enc v.1 = (r.result, r.finals)
  /-- `v.2` is the world after `r` -/
  worldEq : v.2 = r.world

open Std.WP in
/-- A call of an extern, which the callee `callee` names as `name`, in a normal form: when Core's
call of the extern gives back values that encode a Lean value, the normal form's call gives back
such a value and the world after the call. `vcgen` uses it at each call of an extern, and the
evaluation of the extern call by `simp` proves the precondition and reads the postcondition. -/
-- readability-allow: binders (public API invoked via @Effect.extern_triple in Lib/Io.lean, Lib/Sys.lean, Meta/Proofs.lean)
public theorem extern_triple {β : Type} {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Val}
    {world : World} {enc : β → Val × List Val} (name : ExternName)
    (named : ∀ args world, ctx.call callee sig args world = ctx.callExtern name sig args world) :
    Std.WP.Triple (call ctx callee sig args world enc)
      (∃ r, ctx.callExtern name sig args world = some r ∧ ∃ b, enc b = (r.result, r.finals))
      (fun v => ∃ r, ExternResultMatch ctx name sig args world enc v r) Lean.Order.bot := by
  apply Std.WP.Triple.intro
  rintro ⟨r, hr, found⟩
  have hcall : ctx.call callee sig args world = some r := by rw [named, hr]
  have : call ctx callee sig args world enc = some (Classical.choose found, r.world) := by
    simp only [call, hcall, found, dite_true]
  rw [this]
  exact ⟨r, hr, Classical.choose_spec found, rfl⟩

/-- What follows a join from the world `w` whose branches `x` give back the world first: `k` of
the world and the rest of the result. -/
@[expose]
public def bindJoin {α β : Type} (_w : World) (x : Option (World × α)) (k : World → α → Option β) :
    Option β :=
  x >>= fun r => k r.1 r.2

open Std.WP in
/-- The triple of an effectful function's postcondition, which says that the world after the call
extends the one before by events that meet `ensures`, and a clause that every result meets where
the precondition holds, give the triple of the postcondition conjoined with the clause. `mp def`
proves the specification of a function that publishes `keeps` or is marked `atomic` this way, so
the automation or `mp prove` proves the `ensures` clause alone. -/
-- readability-allow: binders (combinator unified by refine in Meta/Atomic.lean)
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
  obtain ⟨r, rfl, hpost⟩ := Triple.option_some hensures hpre
  obtain ⟨events, hw, hens⟩ := hpost
  exact ⟨events, hw, hens, hclause hpre r rfl⟩

/-- The values of a run of bytes are their `Core.byteVal`s, which the lemmas of
`Core/ExternBytes.lean` read. The triple of an extern that moves bytes rewrites with it. -/
public theorem map_toVal_u8 (bytes : List UInt8) : bytes.map Data.toVal = bytes.map Core.byteVal :=
  rfl

/-- A slice holds a list exactly when the list is no longer than a size counts. -/
@[simp]
public theorem exists_slice_toList {α : Type} {l : List α} :
    (∃ s : Millipede.Slice α, s.toList = l) ↔ l.length ≤ Millipede.sizeMax :=
  ⟨fun ⟨s, same⟩ => by
    rw [← same]
    exact s.bounded, fun bounded => ⟨⟨l, bounded⟩, rfl⟩⟩

/-- A slice of values of a type that fits is admitted as what a call passes for a slice of that
type, whatever computed it, which the automation rewrites with before it unfolds
`Ty.admitsPassed`, as it does with `Data.admits_of_fits`. -/
-- readability-allow: binders (public simp rewrite rule with typeclass instances; consumed by external proofs)
public theorem admitsPassed_slice {α : Type} [Data α] [Data.Fits α] {width : Width}
    {exclusive : Bool} {ty : Ty} (s : Millipede.Slice α) (same : Data.ty α = ty) :
    (Ty.slice exclusive ty).admitsPassed width (Data.toVal s) = true := by
  subst same
  simp [Ty.admitsPassed, Data.Fits.fits]

/-! ## Extern contracts -/

/-- Evidence that the oracle's answer to an extern call with parameter words `words` and input
bytes `bytesIn` appends the answered event to the world and decodes to `r.result`. This is
proof-only evidence. -/
public structure ExternReply (ctx : Ctx) (name : ExternName) (sig : Sig) (world : World)
    (words : List Nat) (bytesIn rest : List UInt8) (r : CallResult) : Prop where
  /-- the world after the call appends the event answered by the oracle -/
  worldEq : r.world = world ++ [⟨⟨name, words, bytesIn⟩, ctx.oracle world ⟨name, words, bytesIn⟩⟩]
  /-- decoding the oracle's answer with trailing bytes `rest` gives `r.result` -/
  resultOk :
    externResult ctx.width sig.result (ctx.oracle world ⟨name, words, bytesIn⟩) rest = some r.result

/-- Core inputs of one extern call site. This is data. -/
public structure ExternCallSite where
  /-- Core evaluation context -/
  ctx : Ctx
  /-- extern name being invoked -/
  name : ExternName
  /-- Core signature of the extern -/
  sig : Sig
  /-- Core argument values passed to the extern -/
  passed : List Val
  /-- world before the call -/
  world : World

/-- Decoded parameters and byte slices extracted from a successful `Ctx.callExtern`. This is
data. -/
private structure ExternAnswerData where
  /-- decoded extern parameters -/
  params : List ExternParam
  /-- input bytes passed to the extern -/
  bytesIn : List UInt8
  /-- trailing bytes left after decoding the extern result -/
  restBytes : List UInt8

/-- Proof that `ans` witnesses a `Ctx.callExtern` returning `r`. This is proof-only evidence. -/
private structure ExternAnswerWitness (site : ExternCallSite) (r : CallResult)
    (ans : ExternAnswerData) : Prop where
  /-- parameter decoding succeeds with `ans.params` -/
  paramsOk : externParams site.ctx.width site.sig.params site.passed = some ans.params
  /-- the oracle's answer matches `r`'s world and result -/
  reply :
    ExternReply site.ctx site.name site.sig site.world (ans.params.flatMap (·.words)) ans.bytesIn
      ans.restBytes r

/-- An extern call that returns `r` yields an `ExternAnswerData` and `ExternAnswerWitness`. -/
private theorem callExtern_answered_witness {site : ExternCallSite} {r : CallResult}
    (h : site.ctx.callExtern site.name site.sig site.passed site.world = some r) :
    ∃ ans, ExternAnswerWitness site r ans :=
  match site, h with
  | { ctx, name, sig, passed, world }, h => by
    unfold Ctx.callExtern at h
    cases name <;> simp only [Bool.true_or, Bool.false_or] at h <;> (repeat' split at h) <;>
      first
      | ( obtain rfl := Option.some.inj h
          exact
            ⟨⟨_, _, _⟩,
              { paramsOk := by assumption
                reply := { worldEq := rfl, resultOk := by assumption } }⟩)
      | cases h

/-- An extern call appends one event, the call of its name with the words of the passed values,
answered by the oracle. -/
-- readability-allow: binders (public API consumed by Lib/Io.lean and Link/Traces.lean)
public theorem callExtern_answered {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    ∃ (params : List ExternParam) (bytesIn : List UInt8) (rest : List UInt8),
      externParams ctx.width sig.params passed = some params ∧
        ExternReply ctx name sig world (params.flatMap (·.words)) bytesIn rest r := by
  obtain ⟨ans, w⟩ := callExtern_answered_witness (site := ⟨ctx, name, sig, passed, world⟩) h
  exact ⟨ans.params, ans.bytesIn, ans.restBytes, w.paramsOk, w.reply⟩

/-- The event `e` answers as the contract `post` of the extern `name` says: when `e` is a call of
`name`, then at every width at which the values `passed` cross the call as `e`'s words and the
answer reads as the result `b`, `post passed b` holds. This is the assumption about the world that
an extern contract states, and it is proof-only. Its result is a word, a byte or `()`, which reads
the same at every width, and the words of scalar arguments either read the same at both widths or
differ in number, so the assumption is about the width the event was made at. -/
@[expose]
public def Answers {β : Type} (name : ExternName) (sig : Sig) (enc : β → Val)
    (post : List Val → β → Prop) (e : Event) : Prop :=
  e.call.name = name →
    ∀ (width : Width) (passed : List Val) (params : List ExternParam) (b : β),
      externParams width sig.params passed = some params →
        e.call.args = params.flatMap (·.words) →
        (∃ rest, externResult width sig.result e.answer rest = some (enc b)) → post passed b

/-- Data of an extern call and its contract for `answers_of_called_aux`. This is data. -/
private structure ExternContractCall (β : Type) where
  /-- Core evaluation context of the call -/
  ctx : Ctx
  /-- extern name being invoked -/
  name : ExternName
  /-- Core signature of the extern -/
  sig : Sig
  /-- Core argument values passed to the extern -/
  passed : List Val
  /-- world before the call -/
  world : World
  /-- encodes the Lean return value as a Core value -/
  enc : β → Val
  /-- contract postcondition over passed Core values and Lean result -/
  post : List Val → β → Prop

/-- A call of an extern gives back a result that meets the extern's contract when its event
answers as the contract says. -/
private theorem answers_of_called_aux {β : Type} {c : ExternContractCall β} {finals : List Val}
    {res : β} {w' : World}
    (called :
      ∃ r,
        ExternResultMatch c.ctx c.name c.sig c.passed c.world (fun _ : Unit => (c.enc res, finals))
          ((), w') r) :
    ∀ e, w' = c.world ++ [e] → Answers c.name c.sig c.enc c.post e → c.post c.passed res := by
  obtain ⟨r, hmatch⟩ := called
  obtain ⟨ans, w⟩ :=
    callExtern_answered_witness (site := ⟨c.ctx, c.name, c.sig, c.passed, c.world⟩) hmatch.called
  intro e he answers
  have same := List.append_inj_right' (he.symm.trans (hmatch.worldEq.trans w.reply.worldEq)) rfl
  simp only [List.cons.injEq, and_true] at same
  subst same
  have henc := hmatch.encoded
  simp only [Prod.mk.injEq] at henc
  exact
    answers rfl c.ctx.width c.passed ans.params res w.paramsOk rfl
      ⟨ans.restBytes, by rw [w.reply.resultOk, henc.1]⟩

/-- Encoding of an extern call's result value and exclusive-slice final values into Core values.
This is data. -/
public structure ExternFinalsEncoder (β γ : Type) where
  /-- encodes the Lean return value as a Core value -/
  enc : β → Val
  /-- encodes the final values of exclusive slices as Core values -/
  fin : γ → List Val

/-- A call of an extern gives back a result that meets the extern's contract when its event
answers as the contract says. The triple of an extern with a contract states this, so a caller's
proof uses the contract wherever it assumes it of the call's event. -/
public theorem answers_of_called {β : Type} (site : ExternCallSite) {enc : β → Val}
    {post : List Val → β → Prop} {v : β × World}
    (called :
      ∃ r,
        ExternResultMatch site.ctx site.name site.sig site.passed site.world (fun b => (enc b, []))
          v r) :
    ∀ e,
      v.2 = site.world ++ [e] → Answers site.name site.sig enc post e → post site.passed v.1 := by
  obtain ⟨r, h⟩ := called
  exact
    answers_of_called_aux (c := ⟨site.ctx, site.name, site.sig, site.passed, site.world, enc, post⟩)
      (finals := []) (res := v.1) (w' := v.2) ⟨r, h.called, h.encoded, h.worldEq⟩

/-- `answers_of_called` for an extern that gives back final values of exclusive slices after its
result, which the contract does not read. -/
public theorem answers_of_called_finals {β γ : Type} (site : ExternCallSite)
    (encode : ExternFinalsEncoder β γ) {post : List Val → β → Prop} {v : (β × γ) × World}
    (called :
      ∃ r,
        ExternResultMatch site.ctx site.name site.sig site.passed site.world
          (fun b => (encode.enc b.1, encode.fin b.2)) v r) :
    ∀ e,
      v.2 = site.world ++ [e] →
        Answers site.name site.sig encode.enc post e → post site.passed v.1.1 := by
  obtain ⟨r, h⟩ := called
  exact
    answers_of_called_aux (c :=
      ⟨site.ctx, site.name, site.sig, site.passed, site.world, encode.enc, post⟩) (finals :=
      encode.fin v.1.2) (res := v.1.1) (w' := v.2) ⟨r, h.called, h.encoded, h.worldEq⟩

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
@[expose]
public def ReactorContract.spec {R : Type} [Data R] (contract : ReactorContract R) (sig : Sig) :
    Spec :=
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
