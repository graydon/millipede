module

public import Millipede.Examples.Servers.LineProto
public import Millipede.Link.Traces

/-!
# A line server that conforms to its protocol

`lineServer` greets its client with `hi\n`, then reads the client's input one byte at a time and
answers each line with the number of bytes in it, modulo 1000, as three digits and a newline.
When the input ends it writes `bye\n` and exits with status 0.

The root holds whether the server has closed and the length of the current line. The state of
the protocol's monitor, `Millipede.Examples.Line.protocol`, is a function of the root, `phaseOf`,
so the monitor costs nothing at run time. The contract of `lineInit` says that the monitor runs
over its events from its start to the root's phase, and that of `lineStep` that it runs over the
step's events from the root's phase before to its phase after, assuming the contract of
`readByte`. The program's trace invariant is then conformance to the monitor, and its obligations
follow from the two contracts by the monitor's lemmas.

`lineServer_conforms` carries the invariant to the machine: under the headline theorem's
conclusion, the source's obligations, and an oracle that meets the contracts of the externs, the
protocol accepts every prefix of the trace of the compiled program.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Line

/-- The root of `lineServer`. This is data. -/
public structure LineRoot where
  /-- whether the closing message is written -/
  closed : Bool
  /-- the number of bytes of the current line read so far -/
  count : UInt64
  deriving Data

/-- The phase of the protocol between calls of `lineStep`, read from the root. -/
public def phaseOf (r : LineRoot) : Phase := if r.closed then .closed else .reading

-- the automation reads the writes of a branch as a list of events
attribute [local grind =] Trace.always_cons Trace.Calls
attribute [local grind .] Trace.always_nil

public mp def lineInit (r : &mut LineRoot)
    ensures r'.closed = false ∧ events.length = 3 ∧ Trace.Always (Trace.Calls writeName) events :
    Unit := do
  r.closed := false
  r.count := 0
  let _ := writeByte stdoutFd 'h'
  let _ := writeByte stdoutFd 'i'
  let _ := writeByte stdoutFd '\n'

public mp def lineStep (r : &mut LineRoot)
    ensures Trace.Always readByte.Assumption events →
      (r.closed = true → r'.closed = true ∧ events.length = 1 ∧
        Trace.Always (Trace.Calls (.syscall 60)) events) ∧
      (r.closed = false → events ≠ [] ∧ ∀ e rest, events = e :: rest → e.call.name = readName ∧
        (e.answer.result % 2 ^ 64 = 10 → r'.closed = false ∧ rest.length = 4 ∧
          Trace.Always (Trace.Calls writeName) rest) ∧
        (e.answer.result % 2 ^ 64 < 256 → e.answer.result % 2 ^ 64 ≠ 10 →
          r'.closed = false ∧ rest = []) ∧
        (e.answer.result % 2 ^ 64 = 256 → r'.closed = true ∧ rest.length = 4 ∧
          Trace.Always (Trace.Calls writeName) rest) ∧
        e.answer.result % 2 ^ 64 ≤ 256) : Unit := do
  if r.closed then
    let _ := exit 0
  else
    let c := readByte stdinFd
    if c ≥ endOfInput then
      let _ := writeByte stdoutFd 'b'
      let _ := writeByte stdoutFd 'y'
      let _ := writeByte stdoutFd 'e'
      let _ := writeByte stdoutFd '\n'
      r.closed := true
    else if c == '\n' then
      writeCount r.count
      r.count := 0
    else
      r.count := r.count +% 1

mp program lineServer units [Millipede.Examples.Servers.LineProto] (root : LineRoot) init lineInit
  step lineStep trace (protocol.Conforms phaseOf) invariant fun _ => True

/-- A step moves the monitor from the root's phase before to its phase after, where the reads meet
the contract of `readByte`. -/
public theorem lineStep_run {r r' : LineRoot} {trace events : List Event} {width : Core.Width}
    (post : lineStep.Post r () r' trace events width)
    (assumed : Trace.Always readByte.Assumption events) :
    protocol.run (phaseOf r) events = some (phaseOf r') := by
  cases closedBefore : r.closed
  · obtain ⟨nonempty, read⟩ := (post assumed).2 closedBefore
    obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    obtain ⟨name, newline, byte, ended, bounded⟩ := read e rest rfl
    simp only [phaseOf, closedBefore, Bool.false_eq_true, ite_false, Trace.Monitor.run_cons,
      protocol_step_read name, Phase.read]
    by_cases isNewline : e.answer.result % 2 ^ 64 = 10
    · obtain ⟨closed, length, writes⟩ := newline isNewline
      simp [isNewline, protocol_run_writes _ rest writes, length, closed, Phase.writes,
        Phase.write]
    by_cases isEnd : e.answer.result % 2 ^ 64 = 256
    · obtain ⟨closed, length, writes⟩ := ended isEnd
      simp [isEnd, protocol_run_writes _ rest writes, length, closed, Phase.writes, Phase.write]
    · obtain ⟨closed, rfl⟩ := byte (by omega) isNewline
      simp [isNewline, show e.answer.result % 2 ^ 64 < 256 by omega, closed]
  · obtain ⟨closed, one, exits⟩ := (post assumed).1 closedBefore
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp one
    simp_all [phaseOf, protocol, Trace.Calls]

/-- The program's trace invariant, conformance to the protocol, holds: `lineInit` writes the
greeting and `lineStep` moves the monitor from phase to phase. -/
public theorem lineServer_traceObligations : lineServer.TraceObligations where
  establishes _ _ root' events _ _ post := by
    obtain ⟨closed, length, writes⟩ := post
    refine Trace.Monitor.Conforms.init ?_
    rw [protocol_run_writes _ events writes, length]
    simp [closed, phaseOf, protocol, Phase.writes, Phase.write]
  preserves width _ _ trace _ conforms _ assumed post :=
    conforms.step (lineStep_run (width := width) (trace := trace) post assumed)
  enables _ _ _ := trivial

open Link Sim in
/-- Where the headline theorem holds of the program, its sources meet their obligations, the
contracts of its reactor are those of `lineInit` and `lineStep`, and the oracle meets the contract
of `readByte`, the protocol accepts every prefix of the compiled program's trace. -/
public theorem lineServer_conforms {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) lineServer)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning lineServer specs)
    (contracts : specs.contracts lineServer.init = lineInit.coreSpec.contract ∧
      specs.contracts lineServer.step = lineStep.coreSpec.contract)
    (meets : OracleMeets oracle lineServer.Assumed)
    (starts : Reactor.start toolchain.width lineServer = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → protocol.Accepts trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor lineServer_traceObligations (protocol.gives phaseOf) contracts)
    meets starts

end Millipede.Examples.Line

mp unit
