module

public import Millipede.Examples.Kv.KvServer

/-!
# The key-value server answers as the model does

`kv` conforms to its protocol, which `kv_conforms` states over the compiled program's trace. This
module states more of the same trace: the bytes the program writes are those of the model's
answers to the requests it reads. The trace invariant `Serves` is conformance to the monitor
`Spec.wire` of `KvWire` through `connOf`, which reads the model from the root: the store's view,
the count of requests served, where the stream of requests is and the bytes of the response still
owed. The contracts of `kvInit` and `kvStep` say that the monitor moves from the root before the
call to the root after it, so the invariant holds from the first call and is kept by each step.

The monitor starts from the count of requests that the root holds when `init` runs, which nothing
fixes, so the theorem quantifies over it. A prefix of the trace can end within a response, so what
it states of the bytes written is that they and the bytes still owed are the model's.
-/

namespace Millipede.Examples.Kv

open Millipede Millipede.Lib

/-- The trace invariant of the model's protocol: the root conforms to the monitor from some count
of requests served, is well formed and has the configuration `init` sets. -/
@[expose] public def Serves (r : Server) (t : List Event) : Prop :=
  (∃ n, (Spec.wire n).Conforms connOf r t) ∧ r.Wf ∧ r.cfg = cfg0

/-- The trace invariant of the model's protocol holds: `kvInit` runs the monitor from its start to
the root after it, and each step runs it from the root before the step to the root after it. -/
public theorem kv_serves_traces : Effect.ReactorTraces ⟨kvInit.Pre, kvInit.Post⟩
    ⟨kvStep.Pre, kvStep.Post⟩ kv.Assumed Serves where
  establishes _ r _ _ _ assumed post :=
    ⟨⟨r.served.toNat, Trace.Monitor.Conforms.init
      ((Spec.wire_run _ 0 _ _).trans (post.2.2.2.1 (assumed_reads assumed)))⟩, post.1, post.2.1⟩
  preserves _ _ _ _ _ inv _ assumed post :=
    have ⟨⟨n, conforms⟩, _, cfg⟩ := inv
    ⟨⟨n, conforms.step ((Spec.wire_run n 0 _ _).trans
      (post.2.2.2.1 cfg (assumed_reads assumed)))⟩, post.1, post.2.1.trans cfg⟩
  enables _ _ inv := inv.2.1

open Link Sim in
/-- **The server answers as the model does.** Where the headline theorem holds of the program, its
sources meet their obligations, the contracts of its reactor are those of `kvInit` and `kvStep`,
and the oracle meets the contract of `readByte`, every prefix of the compiled program's trace is
the model's run on the bytes it reads, from some count of requests served: the bytes it writes,
followed by those it still owes, are the greeting and the encodings of the model's responses to
the frames of the bytes read, in order, and the model after them is the store's. -/
public theorem kv_serves {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) kv)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning kv specs)
    (contracts : specs.contracts kv.init = kvInit.coreSpec.contract ∧
      specs.contracts kv.step = kvStep.coreSpec.contract)
    (meets : OracleMeets oracle kv.Assumed)
    (starts : Reactor.start toolchain.width kv = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → ∃ served c, Spec.Streams served trace c := by
  have gives : Trace.Gives Serves fun t => ∃ n, (Spec.wire n).Accepts t :=
    { closed := fun _ _ pre ⟨n, accepts⟩ =>
        ⟨n, (Spec.wire n).accepts_prefixClosed _ _ pre accepts⟩
      empty := ⟨0, _, rfl⟩
      implies := fun _ _ inv =>
        have ⟨⟨n, conforms⟩, _⟩ := inv
        ⟨n, conforms.accepts⟩ }
  intro trace prefixes
  obtain ⟨n, c, runs⟩ := holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor kv_serves_traces gives contracts) meets starts trace prefixes
  exact ⟨n, c, Spec.wire_stream runs⟩

end Millipede.Examples.Kv
