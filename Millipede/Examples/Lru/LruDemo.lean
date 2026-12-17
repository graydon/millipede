module

public import Millipede.Examples.Lru.LruRefine
public import Millipede.Link.Traces

/-!
# A run of the LRU cache

A program with a cache as its root fills the cache through `Cache.put`, touches and looks up keys
through `Cache.lookup`, and exits with the sum of the last four lookups, 120. `demoInit`
establishes the empty cache view, `demoRun` tracks the model's `demoOps` run across the loop and
reads `120` from `demo_answers`, and `lruDemo_correct` lifts this to every prefix trace of the
compiled program up to `exit`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lru

/-- The root of `lruDemo`. This is data. -/
public structure DemoRoot where
  /-- the cache -/
  cache : Cache
  deriving Data

mp extern syscall 60 demoExit (status : UInt64) : UInt64

/-- The event exits with status `code`. -/
@[expose] public def DemoExitsWith (code : Nat) (e : Event) : Prop :=
  e.call.name = .syscall 60 ∧ (e.call.args = [code] ∨ e.call.args = [code, 0])

/-- No event in `events` is an exit syscall. -/
@[expose] public def DemoNoExit (events : List Event) : Prop :=
  ∀ e ∈ events, e.call.name ≠ .syscall 60

/-- The trace prefix up to the first exit call. -/
@[expose] public def demoCutExit (trace : List Event) : List Event :=
  (Link.Reactor.cutAtExit (fun c => c.name = .syscall 60) trace).1

/-- Every prefix up to `exit` either has not exited yet or exits with status `120`. -/
@[expose] public def DemoTraceOk (trace : List Event) : Prop :=
  trace = [] ∨ ∃ e, trace = [e] ∧ DemoExitsWith 120 e

/-- The step-boundary world invariant for `lruDemo`. -/
@[expose] public def DemoInv (val : Core.Val) (world : World) : Prop :=
  (∃ r : DemoRoot, Data.toVal r = val ∧ r.cache.Inv ∧
      (DemoNoExit world → world = [] ∧ r.cache.view = [])) ∧
    DemoTraceOk (demoCutExit world)

set_option mp.autoProve false in
public mp def demoInit (r : &mut DemoRoot)
    ensures r'.cache.Inv ∧ r'.cache.view = [] : Unit := do
  Cache.clear (&mut r.cache)

mp prove demoInit by
  mp_vcgen
  · trivial
  · exact ⟨h_clear.1, Cache.clear_view h_clear⟩

-- the value cached under `k`, or 0
set_option mp.autoProve false in
mp def getOr0 (c : &mut Cache) (k : UInt64) requires c.Inv
    ensures c'.Inv ∧ c'.view = (c.view.get k).after ∧
      result = (c.view.get k).value.getD 0 : UInt64 := do
  match Cache.lookup (&mut c) k with
  | ok v => return v
  | err _ => return 0

mp prove getOr0 by
  mp_vcgen
  · simp only [getOr0.Pre, Cache.lookup.Pre] at *
    exact h_pre
  · simp only [getOr0.Post]
    subst_vars
    have hview := Cache.lookup_view h_pre h_lookup
    refine ⟨h_lookup.1, by simp [hview], ?_⟩
    rw [hview]
    simp [answer]
  · simp only [getOr0.Post]
    subst_vars
    have hview := Cache.lookup_view h_pre h_lookup
    refine ⟨h_lookup.1, by simp [hview], ?_⟩
    rw [hview]
    simp [answer]

/-- The first `n` put requests of `demoOps`. -/
private def loopOps (n : Nat) : List Op :=
  (List.range n).map (fun i => .put (i + 1) (10 * (i + 1)))

private theorem loopOps_succ (n : Nat) :
    loopOps (n + 1) = loopOps n ++ [.put (n + 1) (10 * (n + 1))] := by
  simp [loopOps, List.range_succ]

private theorem model_run_answers_length (m : Model) (xs : List Op) :
    (m.run xs).answers.length = xs.length := by
  induction xs generalizing m <;> simp [Model.run, *]

private theorem demoOps_eq :
    demoOps = loopOps 20 ++ [.get 5, .put 21 210, .get 1, .get 5, .get 6, .get 7] := rfl

private theorem demoRun_after (m0 : Model) :
    let m1 := (m0.run (loopOps 20)).after
    let m2 := (m1.get 5).after
    let m3 := m2.put 21 210
    let r1 := m3.get 1
    let r2 := r1.after.get 5
    let r3 := r2.after.get 6
    let r4 := r3.after.get 7
    r4.after = (m0.run demoOps).after := by
  rw [demoOps_eq, Model.run_append]
  simp [Model.run, Model.serve]

private theorem demoRun_sum :
    let m1 := (Model.run [] (loopOps 20)).after
    let m2 := (m1.get 5).after
    let m3 := m2.put 21 210
    let r1 := m3.get 1
    let r2 := r1.after.get 5
    let r3 := r2.after.get 6
    let r4 := r3.after.get 7
    r1.value.getD 0 + r2.value.getD 0 + r3.value.getD 0 + r4.value.getD 0 = 120 := by
  have hlen : (Model.run [] (loopOps 20)).answers.length + 2 = 22 := by
    simp [model_run_answers_length, loopOps]
  have hrun : (Model.run [] demoOps).answers.drop 22 =
      let m1 := (Model.run [] (loopOps 20)).after
      let m2 := (m1.get 5).after
      let m3 := m2.put 21 210
      let r1 := m3.get 1
      let r2 := r1.after.get 5
      let r3 := r2.after.get 6
      let r4 := r3.after.get 7
      [r1.value, r2.value, r3.value, r4.value] := by
    rw [demoOps_eq, Model.run_append, ← hlen]
    simp [Model.run, Model.serve, List.drop_append]
  rw [demo_answers] at hrun
  injection hrun with h1 htl
  injection htl with h2 htl2
  injection htl2 with h3 htl3
  injection htl3 with h4 _
  simp [← h1, ← h2, ← h3, ← h4]

-- the requests of the run, which give the sum of the four values read at the end
set_option mp.autoProve false in
mp def demoRun (c : &mut Cache) requires c.Inv
    ensures c'.Inv ∧ c'.view = (c.view.run demoOps).after ∧
      (c.view = [] → result = 120) : UInt64 := do
  let mut k : UInt64 := 1
  for _ in 0...<20 invariant pref _ =>
      c'.Inv ∧ c'.view = (c.view.run (loopOps pref.length)).after ∧
      k'.toNat = pref.length + 1 do
    Cache.put (&mut c) k (k *% 10)
    k := k +% 1
  let _ := getOr0 (&mut c) 5
  Cache.put (&mut c) 21 210
  let a := getOr0 (&mut c) 1
  let b := getOr0 (&mut c) 5
  let d := getOr0 (&mut c) 6
  let e := getOr0 (&mut c) 7
  return a +% b +% d +% e

mp prove demoRun by
  mp_vcgen
  case loop_entry => exact ⟨h_pre, rfl, rfl⟩
  case loop_exit =>
    simp only [demoRun.Post]
    have hview1 : c'.view = (c.view.run (loopOps 20)).after := by
      simpa [length_range_usize] using hinv.2.1
    have hrun := demoRun_after c.view
    refine ⟨h_getOr0_5.1, ?_, fun hc0 => ?_⟩
    · simp [hview1, h_getOr0.2.1, Cache.put_view h_getOr0.1 h_put,
        h_getOr0_2.2.1, h_getOr0_3.2.1, h_getOr0_4.2.1, h_getOr0_5.2.1, hrun]
    · have ha := h_getOr0_2.2.2
      have hb := h_getOr0_3.2.2
      have hd := h_getOr0_4.2.2
      have he := h_getOr0_5.2.2
      simp only [UInt64.reduceToNat, hview1, h_getOr0.2.1, Cache.put_view h_getOr0.1 h_put,
        h_getOr0_2.2.1, h_getOr0_3.2.1, h_getOr0_4.2.1, hc0] at ha hb hd he
      have hsum := demoRun_sum
      dsimp only at hsum
      simp only [UInt64.toNat_add]
      omega
  case loop_step =>
    have hlt : pref.length < 20 := by
      have hlen : (pref ++ cur :: suff).length = 20 := by
        rw [← hsplit]
        simp [length_range_usize]
      simp only [List.length_append, List.length_cons] at hlen
      omega
    have hk : k'.toNat = pref.length + 1 := hinv.2.2
    have hmul : (k' * 10).toNat = 10 * (pref.length + 1) := by
      simp only [UInt64.toNat_mul, UInt64.reduceToNat]
      rw [hk, Nat.mod_eq_of_lt (by omega)]
      omega
    have hk1 : (k' + 1).toNat = (pref ++ [cur]).length + 1 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat, List.length_append, List.length_singleton]
      rw [hk, Nat.mod_eq_of_lt (by omega)]
    refine ⟨h_put.1, ?_, hk1⟩
    rw [Cache.put_view hinv.1 h_put, hinv.2.1, hk, hmul, List.length_append,
      List.length_singleton, loopOps_succ, Model.run_append]
    simp [Model.run, Model.serve]
  all_goals simp only [demoRun.Pre, Cache.put.Pre, getOr0.Pre] at *
  all_goals first
    | exact hinv.1
    | exact h_getOr0.1
    | exact h_put.1
    | exact h_getOr0_2.1
    | exact h_getOr0_3.1
    | exact h_getOr0_4.1

private theorem natBytes_8_small {n : Nat} (hn : n < 256) :
    Memory.natBytes n 8 = [UInt8.ofNat n, 0, 0, 0, 0, 0, 0, 0] := by
  have h0 : Memory.natBytes 0 7 = [0, 0, 0, 0, 0, 0, 0] := by decide
  rw [show (8 : Nat) = 7 + 1 from rfl, Memory.natBytes_succ, Nat.div_eq_of_lt hn, h0]

open Std.WP in
private theorem demoExit_triple (ctx : Core.Ctx) (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.syscall 60) demoExit.sig [Data.toVal status] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      True
      (fun v => ∃ e, v.2 = w ++ [e] ∧ e.call.name = .syscall 60 ∧
        (status.toNat < 256 → DemoExitsWith status.toNat e))
      Lean.Order.bot := by
  apply Triple.intro
  intro _
  have hbase := @Effect.extern_triple UInt64 ctx (.syscall 60) demoExit.sig
    [Data.toVal status] w (fun x : UInt64 => (Data.toVal x, []))
    (.syscall 60) (fun _ _ => rfl)
  have hlt64 : status.toNat < 18446744073709551616 := status.toNat_lt
  have hpre : ∃ r, ctx.callExtern (.syscall 60) demoExit.sig [Data.toVal status] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt <;>
      · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
          demoExit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
          Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
          Core.Width.bytes, Data.toVal_u64, hlt64, Millipede.Effect.exists_toNat_u64]
        exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hr
  refine ⟨_, hw.trans hworld, rfl, fun hb => ⟨rfl, ?_⟩⟩
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [demoExit.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, natBytes_8_small hb, Core.Layout.bytesToNat,
      Nat.mod_eq_of_lt hb, hlt64] at hparams
    subst hparams
    exact Or.inr rfl
  · simp (disch := first | omega | decide) [demoExit.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
      Millipede.toNat_lt_u64] at hparams
    subst hparams
    exact Or.inl rfl

set_option mp.autoProve false in
public mp def demoStep (r : &mut DemoRoot) requires r.cache.Inv
    ensures r'.cache.Inv ∧ r'.cache.view = (r.cache.view.run demoOps).after ∧
      Trace.Always (Trace.Calls (.syscall 60)) events ∧
      (r.cache.view = [] → ∃ e, events = [e] ∧ DemoExitsWith 120 e) : Unit := do
  let s := demoRun (&mut r.cache)
  let _ := demoExit s

mp prove demoStep by
  intro ctx _ world
  have h_exit := demoExit_triple ctx
  mp_vcgen [h_exit]
  all_goals try exact h_pre
  all_goals try exact True.intro
  simp only [demoStep.Post]
  subst_vars
  obtain ⟨e, hew, hname, hex⟩ := ‹∃ e : Event, _ ∧ e.call.name = .syscall 60 ∧ _›
  refine ⟨[e], hew, h_demoRun.1, h_demoRun.2.1, ?_, fun hc0 => ⟨e, rfl, ?_⟩⟩
  · simp [Trace.Always, Trace.Calls, hname]
  · have h120 := h_demoRun.2.2 hc0
    rw [h120] at hex
    exact hex (by decide)

mp program lruDemo units [Millipede.Lib.Map, Millipede.Lib.Links, Millipede.Examples.Lru.LruCache]
  (root : DemoRoot) init demoInit step demoStep invariant fun r => r.cache.Inv

/-- `demoInit` establishes `lruDemo.Invariant`. -/
public theorem demoInit_establishes (r : DemoRoot) (r' : Unit × DemoRoot)
    (h : demoInit r = some r') : lruDemo.Invariant r'.2 :=
  (Triple.post_of_eq_some r' (demoInit.spec r) (demoInit.pre_of_isSome r) h).1

private theorem demoCutExit_eq_of_noExit : ∀ {a : List Event}, DemoNoExit a → demoCutExit a = a
  | [], _ => rfl
  | e :: rest, h => by
    have hne : e.call.name ≠ .syscall 60 := h e List.mem_cons_self
    have hrest : DemoNoExit rest := fun x hx => h x (List.mem_cons_of_mem e hx)
    simp only [demoCutExit, Link.Reactor.cutAtExit, hne, decide_false, Bool.false_eq_true,
      ite_false]
    congr 1
    exact demoCutExit_eq_of_noExit hrest

private theorem demoCutExit_append_of_exited :
    ∀ {a b : List Event}, ¬ DemoNoExit a → demoCutExit (a ++ b) = demoCutExit a
  | [], _, h => absurd (fun _ hm => nomatch hm) h
  | e :: rest, b, h => by
    by_cases hex : e.call.name = .syscall 60
    · simp [demoCutExit, Link.Reactor.cutAtExit, hex]
    · have hrest : ¬ DemoNoExit rest := fun hno => h fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hex
        · exact hno x hmem
      simpa [demoCutExit, Link.Reactor.cutAtExit, hex] using
        demoCutExit_append_of_exited (b := b) hrest

private theorem demoCutExit_prefix {a b : List Event} (h : a <+: b) :
    demoCutExit a <+: demoCutExit b := by
  obtain ⟨rest, rfl⟩ := h
  by_cases hna : DemoNoExit a
  · induction a with
    | nil => simp [demoCutExit, Link.Reactor.cutAtExit]
    | cons e r ih =>
      have hne : e.call.name ≠ .syscall 60 := hna e List.mem_cons_self
      have hnr : DemoNoExit r := fun x hx => hna x (List.mem_cons_of_mem e hx)
      simpa [demoCutExit, Link.Reactor.cutAtExit, hne] using ih hnr
  · rw [demoCutExit_append_of_exited hna]
    exact List.prefix_refl _

private theorem demoTraceOk_prefixClosed :
    Trace.PrefixClosed (fun t => DemoTraceOk (demoCutExit t)) := by
  intro a b hp hb
  have hc := demoCutExit_prefix hp
  rcases hb with hnil | ⟨e, heq, hex⟩
  · rw [hnil] at hc
    exact Or.inl (List.prefix_nil.mp hc)
  · rw [heq] at hc
    cases hcut : demoCutExit b with
    | nil => exact Or.inl rfl
    | cons x xs =>
      rw [hcut] at hc
      obtain ⟨rest, hrest⟩ := hc
      cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
        rcases hrest with ⟨rfl, -⟩
        exact Or.inr ⟨x, rfl, hex⟩
      | cons _ _ =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        cases hrest.2

open Link in
/-- The trace invariant of `lruDemo`: `demoInit` clears the cache to the empty view, and the first
step runs `demoOps`, sums the final four lookups to `120`, and emits `exit 120`. -/
public theorem lruDemo_traceObligations (toolchain : Toolchain) (specs : ProgramSpecs)
    (contracts : specs.contracts lruDemo.init = demoInit.coreSpec.contract ∧
      specs.contracts lruDemo.step = demoStep.coreSpec.contract) :
    TraceObligations toolchain lruDemo specs (fun _ => True) DemoInv
      (fun t => DemoTraceOk (demoCutExit t)) where
  establishes root _ root' r events hreq hens finals hworld _ := by
    rw [contracts.1] at hreq hens
    obtain ⟨x, hx, ⟨_, r0⟩, hfin, hpost⟩ := hens.2
    subst hfin
    have hval : Data.toVal r0 = root' := by simpa using finals
    have hev : events = [] := by simpa using hworld.symm
    subst hev
    rw [hworld]
    exact ⟨⟨r0, hval, hpost.1, fun _ => ⟨rfl, hpost.2⟩⟩, Or.inl rfl⟩
  preserves root world inv root' r events hreq hens finals hworld _ := by
    obtain ⟨⟨r0, hval, hinv, hno⟩, hok⟩ := inv
    rw [contracts.2] at hreq hens
    obtain ⟨x, hx, pre⟩ := hreq
    rw [← hval] at hx
    simp only [List.cons.injEq, and_true] at hx
    obtain rfl : r0 = x := Data.toVal_inj.mp hx
    have hrx : [root] = (fun __mp_p => [Data.toVal __mp_p]) r0 := by
      dsimp only
      rw [hval]
    obtain ⟨⟨_, r1⟩, added, hfin, hworld', post⟩ := hens r0 hrx pre
    have hval1 : Data.toVal r1 = root' := by
      simp only [Prod.mk.injEq] at hfin
      exact (congrArg List.head? hfin.2 |>.trans (congrArg List.head? finals) |> fun h => by
        simpa using h)
    obtain rfl : events = added := by simpa [hworld] using hworld'
    rw [hworld]
    by_cases hnw : DemoNoExit world
    · obtain ⟨rfl, hc0⟩ := hno hnw
      obtain ⟨e, rfl, hex⟩ := post.2.2.2 hc0
      have hcut : demoCutExit ([] ++ [e]) = [e] := by
        simp [demoCutExit, Link.Reactor.cutAtExit, hex.1]
      refine ⟨⟨r1, hval1, post.1, fun h => absurd hex.1 (h e (by simp))⟩, ?_⟩
      rw [hcut]
      exact Or.inr ⟨e, rfl, hex⟩
    · have hnoAll : ¬ DemoNoExit (world ++ events) := fun h =>
        hnw fun x hx => h x (List.mem_append_left events hx)
      refine ⟨⟨r1, hval1, post.1, fun h => absurd h hnoAll⟩, ?_⟩
      rw [demoCutExit_append_of_exited hnw]
      exact hok
  gives :=
    { closed := demoTraceOk_prefixClosed
      empty := Or.inl rfl
      implies := fun _ _ h => h.2 }

open Link Sim in
/-- Where the headline theorem holds of `lruDemo`, its sources meet their obligations and the
reactor contracts are those of `demoInit` and `demoStep`, every trace prefix of the compiled
program up to `exit` has either not exited yet or emitted `exit 120`. -/
public theorem lruDemo_correct {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) lruDemo)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning lruDemo specs)
    (contracts : specs.contracts lruDemo.init = demoInit.coreSpec.contract ∧
      specs.contracts lruDemo.step = demoStep.coreSpec.contract)
    (starts : Reactor.start toolchain.width lruDemo = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → DemoTraceOk (demoCutExit trace) :=
  holds.prefixTraces_of_invariant obligations
    (lruDemo_traceObligations toolchain specs contracts) (fun _ _ => trivial) starts

end Millipede.Examples.Lru

mp unit
