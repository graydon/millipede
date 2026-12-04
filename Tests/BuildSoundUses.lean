module

public import Tests.BuildSound
public import Millipede.Top.Requests
public import Millipede.Top.Tally
public import Tests.Tutorial
public import Tests.Generic
public import Tests.MachineEcho
public import Tests.FormatPtSrv
public import Tests.KVRefine
meta import Tests.BuildSound
meta import Millipede.Top.Requests
meta import Millipede.Top.Tally
meta import Tests.Tutorial
meta import Tests.Generic
meta import Tests.MachineEcho
meta import Tests.FormatPtSrv
meta import Tests.KVRefine

@[expose] public section

/-!
# The per-program soundness corollaries on the module path

Each theorem here restates a corollary of `compile_sound` for a program's bytes built as one
module by `Mod.buildOne`, under the corollary's name with the suffix `_mod`. The bytes are sound
for the program by `Mod.buildOne_sound_lib`, because `mp program` gives each program a library
(`p.compLib`), and the corollary's own argument then runs from that soundness through
`SoundFor.behaviour_of_events` or `SoundFor.refines`. `hello` has no library and calls no
function, so its bytes are sound by `Tests.BuildSound.hello_buildOne_sound`.
-/

namespace Millipede.Tests.BuildSoundUses

open Millipede Millipede.Examples

/-! ## `hello` and `revchunks` -/

/-- The bytes of `hello` built as one module load, and for every oracle the machine never gets
stuck, every trace it shows is a prefix of `Hello.spec oracle`, and it shows the whole of it. -/
theorem hello_behaviour_mod {b : ByteArray} (hb : Mod.buildOne {} hello x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ (∀ n, m.trace n <+: Hello.spec oracle) ∧ ∃ n, m.trace n = Hello.spec oracle := by
  obtain ⟨s₀, hl, h⟩ := (BuildSound.hello_buildOne_sound hb).behaviour_of_events
    (fun oracle _ => Hello.spec oracle) hello_events
  exact ⟨s₀, hl, fun oracle => ⟨(h oracle).1, TraceEq.const (h oracle).2⟩⟩

/-- The bytes of `revchunks` built as one module are sound for it. -/
theorem revProg_sound_mod {b : ByteArray} (hb : Mod.buildOne {} revProg x64Linux = .ok b) :
    SoundFor x64Linux revProg b.data.toList :=
  Mod.buildOne_sound_lib revProg.compLib hb revProg.safe

/-- The bytes of `revchunks` built as one module load, and for every oracle the machine never gets
stuck and its trace is the limit of the histories of `RevChunks.spec oracle`. -/
theorem revProg_behaviour_mod {b : ByteArray} (hb : Mod.buildOne {} revProg x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ TraceEq m.trace (fun n => (RevChunks.spec oracle n).1) :=
  (revProg_sound_mod hb).behaviour_of_events _ revProg_events

/-- When every read delivers as many bytes as its count says, every trace that the bytes of
`revchunks` built as one module show is a prefix of a sequence of rounds. -/
theorem revProg_rounds_mod {b : ByteArray} (hb : Mod.buildOne {} revProg x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, RevChunks.Honest oracle → let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ ∀ n, ∃ e tr, RevChunks.Rounds e tr ∧ m.trace n <+: tr := by
  obtain ⟨s₀, hl, h⟩ := revProg_behaviour_mod hb
  refine ⟨s₀, hl, fun oracle horacle => ⟨(h oracle).1, fun n => ?_⟩⟩
  obtain ⟨k, hk⟩ := (h oracle).2.1 n
  exact ⟨_, _, spec_rounds oracle horacle k, hk⟩

/-! ## Programs whose soundness is the whole corollary -/

/-- The bytes of the request server over the pool allocator built as one module are sound for it. -/
theorem reqsPool_sound_mod {b : ByteArray} (hb : Mod.buildOne {} ReqsPool.prog x64Linux = .ok b) :
    SoundFor x64Linux ReqsPool.prog b.data.toList :=
  Mod.buildOne_sound_lib ReqsPool.prog.compLib hb ReqsPool.prog.safe

/-- The bytes of the request server over the bump allocator built as one module are sound for it. -/
theorem reqsBump_sound_mod {b : ByteArray} (hb : Mod.buildOne {} ReqsBump.prog x64Linux = .ok b) :
    SoundFor x64Linux ReqsBump.prog b.data.toList :=
  Mod.buildOne_sound_lib ReqsBump.prog.compLib hb ReqsBump.prog.safe

/-- The bytes of the tally over the pool allocator built as one module are sound for it. -/
theorem poolTally_sound_mod {b : ByteArray} (hb : Mod.buildOne {} PoolTally.prog x64Linux = .ok b) :
    SoundFor x64Linux PoolTally.prog b.data.toList :=
  Mod.buildOne_sound_lib PoolTally.prog.compLib hb PoolTally.prog.safe

/-- The bytes of the tutorial's bracket matcher built as one module are sound for it. -/
theorem brackets_sound_mod {b : ByteArray} (hb : Mod.buildOne {} Tutorial.brackets x64Linux = .ok b) :
    SoundFor x64Linux Tutorial.brackets b.data.toList :=
  Mod.buildOne_sound_lib Tutorial.brackets.compLib hb Tutorial.brackets.safe

/-- The bytes of the program over a generic bump allocator built as one module are sound for it. -/
theorem gProg_sound_mod {b : ByteArray} (hb : Mod.buildOne {} Generic.gProg x64Linux = .ok b) :
    SoundFor x64Linux Generic.gProg b.data.toList :=
  Mod.buildOne_sound_lib Generic.gProg.compLib hb Generic.gProg.safe

/-! ## Servers that refine an abstract machine -/

/-- Every trace that the bytes of `echo` built as one module show is accepted by `echoMachine`, and
the machine never gets stuck. -/
theorem echo_behaviour_mod {b : ByteArray} (hb : Mod.buildOne {} MachineEcho.echo x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ (∀ k, MachineEcho.echoMachine.Accepts oracle (m.trace k)) ∧
        ∀ n, ∃ k, n ≤ (m.trace k).length ∨ MachineEcho.echoMachine.Complete oracle (m.trace k) :=
  (Mod.buildOne_sound_lib MachineEcho.echo.compLib hb MachineEcho.echo.safe).refines
    MachineEcho.echo_refines

/-- Every trace that the bytes of the pass-through server built as one module show is accepted by
its protocol's machine, and the machine never gets stuck. -/
theorem ptsrv_behaviour_mod {b : ByteArray} (hb : Mod.buildOne {} PtSrv.ptsrv x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ (∀ k, PtSrv.ptProto.machine.Accepts oracle (m.trace k)) ∧
        ∀ n, ∃ k, n ≤ (m.trace k).length ∨ PtSrv.ptProto.machine.Complete oracle (m.trace k) :=
  (Mod.buildOne_sound_lib PtSrv.ptsrv.compLib hb PtSrv.ptsrv.safe).refines PtSrv.ptsrv_refines.1

/-! ## The key-value server -/

section

open Millipede.Format.Serve Millipede.Tests.FormatKV Millipede.Tests.KV

/-- The bytes of the key-value server built as one module are sound for it. -/
theorem kvsrv_sound_mod {b : ByteArray} (hb : Mod.buildOne {} FormatKV.kvsrv x64Linux = .ok b) :
    SoundFor x64Linux FormatKV.kvsrv b.data.toList :=
  Mod.buildOne_sound_lib FormatKV.kvsrv.compLib hb FormatKV.kvsrv.safe

/-- Every trace that the bytes of the key-value server built as one module show is accepted by its
protocol's machine, and the machine never gets stuck. -/
theorem kvsrv_refines_mod {b : ByteArray} (hb : Mod.buildOne {} FormatKV.kvsrv x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ (∀ k, KV.kvProto.machine.Accepts oracle (m.trace k)) ∧
        ∀ n, ∃ k, n ≤ (m.trace k).length ∨ KV.kvProto.machine.Complete oracle (m.trace k) :=
  (kvsrv_sound_mod hb).refines KV.kvsrv_refines

/-- The bytes of the key-value server built as one module load, and for every oracle the machine
never gets stuck, every trace it shows is a prefix of the protocol's trace, and it shows all of it. -/
theorem kvsrv_behaviour_mod {b : ByteArray} (hb : Mod.buildOne {} FormatKV.kvsrv x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ (∀ n, m.trace n <+: KV.kvProto.trace oracle) ∧
          ∃ n, m.trace n = KV.kvProto.trace oracle := by
  obtain ⟨s₀, hl, h⟩ := (kvsrv_sound_mod hb).behaviour_of_events
    (fun oracle n => (KV.kvProto.trace oracle).take n) KV.kvsrv_events
  exact ⟨s₀, hl, fun oracle => ⟨(h oracle).1, TraceEq.const (TraceEq.take (h oracle).2)⟩⟩

/-- When the input of the key-value server is the bytes of well-formed requests followed by
nothing or by bytes that do not begin with a request, the bytes built as one module show exactly
the reads, the store's responses and the exit. -/
theorem kvsrv_answers_mod {b : ByteArray} (hb : Mod.buildOne {} FormatKV.kvsrv x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ (oracle : Oracle) (qs : List (Nat × Req)) (tail : List UInt8), (∀ x ∈ qs, x.2.Ok x.1) →
        (Proto.reads oracle).2 = encode qs ++ tail →
        (tail = [] ∨ (tail ≠ [] ∧ reqFmt.parse tail = none)) →
        let tr := (Proto.reads oracle).1 ++
          Proto.writes oracle (Proto.reads oracle).1 (Store.run [] qs) ++
          [Examples.exitEvent (if tail = [] then 0 else 1)]
        let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ (∀ n, m.trace n <+: tr) ∧ ∃ n, m.trace n = tr := by
  obtain ⟨s₀, hl, h⟩ := kvsrv_behaviour_mod hb
  refine ⟨s₀, hl, fun oracle qs tail hok hin htail => ?_⟩
  rw [← trace_of_input oracle qs hok tail hin htail]
  exact h oracle

end

-- Each program builds as one module, so the hypotheses of the theorems above are met.
#guard (Mod.buildOne {} revProg x64Linux).toBool
#guard (Mod.buildOne {} ReqsPool.prog x64Linux).toBool
#guard (Mod.buildOne {} ReqsBump.prog x64Linux).toBool
#guard (Mod.buildOne {} PoolTally.prog x64Linux).toBool
#guard (Mod.buildOne {} Tutorial.brackets x64Linux).toBool
#guard (Mod.buildOne {} Generic.gProg x64Linux).toBool
#guard (Mod.buildOne {} MachineEcho.echo x64Linux).toBool
#guard (Mod.buildOne {} PtSrv.ptsrv x64Linux).toBool
#guard (Mod.buildOne {} FormatKV.kvsrv x64Linux).toBool

end Millipede.Tests.BuildSoundUses
