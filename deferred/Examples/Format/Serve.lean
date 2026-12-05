module

public import Millipede.Top.Refine
public import Millipede.Format.Field

@[expose] public section

/-!
# Servers over formats

A server of this kind reads its whole input into a buffer of 256 bytes, then answers one request
per step and writes the response, and it exits with 0 at the end of the input and with 1 at the
first request that does not parse. What it answers is its protocol `Proto`: a state, its initial
value, and `answer`, which gives for the state and the input left the state after the request,
the bytes of the response and the input after the request, or `none` when no request parses.

The protocol has an abstract machine, `Proto.machine`, and a whole trace under each oracle,
`Proto.trace`: the reads, a `write(1, …)` of each response and the exit. Its theorem
`Proto.trace_complete` says that the trace is the machine's whole trace.

A program refines the machine when its step does what `StepSpec` says, a condition stated over a
`View` of the program's root: the buffer, the length of the input in it, the position of the next
request, whether the input has ended, and the program's state. `Proto.simulation` builds the
simulation of `Program.Simulation.refines` from the contracts of `init` and `step` and from a
relation between the program's state and the protocol's whose answers agree. A server whose state
is the protocol's needs the equality, so its refinement follows from its step's contract alone.

When the requests and responses are values of descriptions, `fmtAnswer fq fr serve` is the
protocol's answer: the request is `Fmt.parse fq` of the input, the handler `serve` answers its
value, and the response's bytes are `Fmt.write fr` of the answer. `Handled` is the contract of a
handler's code against it, and `Handled.of_contracts` derives it from the contracts of a generated
parser and writer and of the handler's model, which is the server's own part of the proof.
`StepSpec.of_handled` then gives the step's contract in the serving phase.
-/

namespace Millipede.Format.Serve

open Millipede

/-! ## The protocol and its machine -/

/-- A server's protocol. -/
structure Proto where
  /-- The state between requests. -/
  S : Type
  /-- The state before the first request. -/
  init : S
  /-- The answer to the request at the front of the input: the state after it, the bytes of the
  response and the input after the request, or `none` when no request parses. -/
  answer : S → List UInt8 → Option (S × List UInt8 × List UInt8)

/-- The call `read(0, buf + len, 256 - len)`. -/
def readCall (len : Nat) : Call := ⟨"read", [0], [], [256 - len]⟩

/-- The call `write(1, bs)`. -/
def writeCall (bs : List UInt8) : Call := ⟨"write", [1], [bs], []⟩

/-- The call `exit(code)`. -/
def exitCall (code : UInt64) : Call := ⟨"exit", [code], [], []⟩

/-- The phase of a server: reading, with the buffer and the number of bytes of input in it, or
serving the input left from a state. -/
inductive Phase (S : Type) where
  | reading (buf : List UInt8) (len : Nat)
  | serving (m : S) (inp : List UInt8)

namespace Proto

variable (P : Proto)

/-- The call the server makes in each phase, and whether it is final. -/
def next : Phase P.S → Option (Call × Bool)
  | .reading _ len => some (readCall len, false)
  | .serving m inp =>
    if inp = [] then some (exitCall 0, true)
    else match P.answer m inp with
      | none => some (exitCall 1, true)
      | some (_, w, _) => some (writeCall w, false)

/-- The phase after the reply `r`. A read's bytes land at `len`; a count of 0, or one above the
room left, ends the input, and so does a full buffer; then the server serves the input from the
initial state. -/
def after : Phase P.S → Reply → Phase P.S
  | .reading buf len, r =>
    let buf' := Flat.splice buf len ((fitOut [256 - len] r.bytesOut).headD [])
    if r.result.toNat = 0 ∨ 256 - len < r.result.toNat then .serving P.init (buf.take len)
    else if len + r.result.toNat = 256 then .serving P.init (buf'.take 256)
    else .reading buf' (len + r.result.toNat)
  | .serving m inp, _ => match P.answer m inp with
    | none => .serving m inp
    | some (m', _, rest) => .serving m' rest

/-- The server as an abstract machine, which starts reading into 256 zero bytes. -/
def machine : AbsMachine := AbsMachine.ofFn (.reading (List.replicate 256 0) 0) P.next P.after

theorem machine_det : P.machine.Det := AbsMachine.ofFn_det _ _ _

/-! ## The whole trace -/

/-- The read phase from the history `h` and the buffer `buf` holding `len` bytes: the history
after the reads and the input. The first argument bounds the number of reads; 257 is enough. -/
def readsN (oracle : Oracle) : Nat → List Event → List UInt8 → Nat → List Event × List UInt8
  | 0, h, buf, len => (h, buf.take len)
  | n + 1, h, buf, len =>
    let r := oracle.answer h (readCall len)
    let h' := h ++ [(readCall len).event r]
    let buf' := Flat.splice buf len ((fitOut [256 - len] r.bytesOut).headD [])
    if r.result.toNat = 0 ∨ 256 - len < r.result.toNat then (h', buf.take len)
    else if len + r.result.toNat = 256 then (h', buf'.take 256)
    else readsN oracle n h' buf' (len + r.result.toNat)

/-- The read phase: the history after the reads, and the input. -/
def reads (oracle : Oracle) : List Event × List UInt8 := readsN oracle 257 [] (List.replicate 256 0) 0

/-- The responses to the requests at the front of `bs` from the state `m`, and the exit status:
0 when `bs` ends after a request, 1 at the first request that does not parse. The first argument
bounds the number of requests. -/
def answersN : Nat → P.S → List UInt8 → List (List UInt8) × UInt64
  | _, _, [] => ([], 0)
  | 0, _, _ :: _ => ([], 1)
  | n + 1, m, b :: bs => match P.answer m (b :: bs) with
    | none => ([], 1)
    | some (m', w, rest) => (w :: (answersN n m' rest).1, (answersN n m' rest).2)

/-- The responses to the requests in `bs` from the initial state, and the exit status. -/
def answers (bs : List UInt8) : List (List UInt8) × UInt64 := P.answersN bs.length P.init bs

/-- The events of writing each of `rs` after the history `h`. -/
def writes (oracle : Oracle) : List Event → List (List UInt8) → List Event
  | _, [] => []
  | h, r :: rs =>
    (writeCall r).event (oracle.answer h (writeCall r)) ::
      writes oracle (h ++ [(writeCall r).event (oracle.answer h (writeCall r))]) rs

/-- The whole trace under the oracle `oracle`: the reads, a `write` of each response, and `exit`. -/
def trace (oracle : Oracle) : List Event :=
  (reads oracle).1 ++ writes oracle (reads oracle).1 (P.answers (reads oracle).2).1 ++
    [stopEvent (exitCall (P.answers (reads oracle).2).2)]

/-- Every request takes at least one byte. -/
def Shrinks : Prop := ∀ m bs m' w rest, P.answer m bs = some (m', w, rest) → rest.length < bs.length

theorem readsN_runs (oracle : Oracle) (f : Nat) (h : List Event) (buf : List UInt8) (len : Nat)
    (hf : 256 - len < f) :
    ∃ as, P.machine.Runs (.reading buf len) as (.serving P.init (readsN oracle f h buf len).2) ∧
      oracle.Agrees h as ∧ (readsN oracle f h buf len).1 = h ++ callEvents as := by
  induction f generalizing h buf len with
  | zero => omega
  | succ f ih =>
    have hc : P.machine.call (.reading buf len) (readCall len) (oracle.answer h (readCall len))
        (P.after (.reading buf len) (oracle.answer h (readCall len))) := ⟨rfl, rfl⟩
    simp only [readsN]
    split
    · refine ⟨[(readCall len, oracle.answer h (readCall len))], .cons hc ?_, ⟨rfl, trivial⟩, rfl⟩
      simp only [after, *, ↓reduceIte]; exact .nil _
    split
    · refine ⟨[(readCall len, oracle.answer h (readCall len))], .cons hc ?_, ⟨rfl, trivial⟩, rfl⟩
      simp only [after, *, ↓reduceIte]; exact .nil _
    obtain ⟨as, hr, ha, he⟩ := ih (h ++ _) _ (len + (oracle.answer h (readCall len)).result.toNat)
      (by omega)
    refine ⟨_, .cons hc (by simp only [after, *, ↓reduceIte]; exact hr), ⟨rfl, ha⟩, ?_⟩
    rw [he]; simp

theorem answersN_runs (hs : P.Shrinks) (oracle : Oracle) (f : Nat) (m : P.S) (bs : List UInt8)
    (h : List Event) (hf : bs.length ≤ f) :
    ∃ as symTab c, P.machine.Runs (.serving m bs) as symTab ∧ oracle.Agrees h as ∧ P.machine.stop symTab c ∧
      writes oracle h (P.answersN f m bs).1 ++ [stopEvent (exitCall (P.answersN f m bs).2)] =
        callEvents as ++ [stopEvent c] := by
  induction f generalizing m bs h with
  | zero =>
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], _, _, .nil _, trivial, rfl, rfl⟩
  | succ f ih =>
    cases bs with
    | nil => exact ⟨[], _, _, .nil _, trivial, rfl, rfl⟩
    | cons b bs =>
      simp only [answersN]
      cases hn : P.answer m (b :: bs) with
      | none =>
        exact ⟨[], _, exitCall 1, .nil _, trivial, by simp [machine, AbsMachine.ofFn, next, hn], rfl⟩
      | some x =>
        obtain ⟨m', w, rest⟩ := x
        have hc : P.machine.call (.serving m (b :: bs)) (writeCall w)
            (oracle.answer h (writeCall w)) (.serving m' rest) :=
          ⟨by simp [next, hn], by simp [after, hn]⟩
        obtain ⟨as, symTab, c, hr, ha, hs', he⟩ :=
          ih m' rest (h ++ _) (by have := hs _ _ _ _ _ hn; simp at this hf; omega)
        exact ⟨_, symTab, c, .cons hc hr, ⟨rfl, ha⟩, hs', by simp [writes, he]⟩

/-- Under every oracle the whole trace of the machine is `P.trace`. -/
theorem trace_complete (hs : P.Shrinks) (oracle : Oracle) : P.machine.Complete oracle (P.trace oracle) := by
  obtain ⟨as, hr, ha, he⟩ := P.readsN_runs oracle 257 [] (List.replicate 256 0) 0 (by decide)
  obtain ⟨bs, symTab, c, hr', ha', hs', he'⟩ :=
    P.answersN_runs hs oracle (reads oracle).2.length P.init (reads oracle).2 (reads oracle).1 (Nat.le_refl _)
  have he0 : (reads oracle).1 = callEvents as := by rw [List.nil_append] at he; exact he
  refine ⟨as ++ bs, symTab, c, hr.append hr', (oracle.agrees_append _ _ _).mpr ⟨ha, ?_⟩, hs', ?_⟩
  · rw [List.nil_append, ← he0]; exact ha'
  · rw [trace, answers, List.append_assoc, he', he0, callEvents_append, List.append_assoc]

end Proto

/-! ## The program's side -/

/-- What a server's root holds, as the protocol sees it: the buffer, the number of bytes of input
in it, the position of the next request, whether the input has ended, and the state. -/
structure View (St : Type) where
  buf : List UInt8
  len : Nat
  pos : Nat
  eof : Bool
  st : St

/-- The input left: the bytes read after the position of the next request. -/
def View.inp {St : Type} (v : View St) : List UInt8 := (v.buf.take v.len).drop v.pos

/-- The bounds of a view: a buffer of 256 bytes, of which `len` are input, and a position within
them. -/
def View.Ok {St : Type} (v : View St) : Prop := v.buf.length = 256 ∧ v.len ≤ 256 ∧ v.pos ≤ v.len

/-- What one read with the reply `a` does: its bytes land at `len`; a count of 0, or one above the
room left, ends the input with the length unchanged; otherwise the length grows by the count, and
the input ends when the buffer is full. -/
def ReadStep {St : Type} (a : Reply) (v v' : View St) : Prop :=
  v'.buf = Flat.splice v.buf v.len ((fitOut [256 - v.len] a.bytesOut).head?.getD []) ∧
  ((a.result.toNat = 0 ∨ 256 - v.len < a.result.toNat) → v'.len = v.len ∧ v'.eof = true) ∧
  (¬ (a.result.toNat = 0 ∨ 256 - v.len < a.result.toNat) →
    v'.len = v.len + a.result.toNat ∧ v'.eof = decide (v.len + a.result.toNat = 256))

/-- What one step of a server does from the view `v` and the history `h`, against the answer
`ans` of its state: the events `evs`, whether it exits (`e`), and the view `v'` after it. Before
the end of the input it makes one read. At the end of the input with no request left it exits
with 0. Otherwise it answers the request at the front of the input left: when none parses it
exits with 1, else it writes the response, and its state and the input left become those after
the request. -/
def StepSpec {St : Type} (ans : St → List UInt8 → Option (St × List UInt8 × List UInt8))
    (oracle : Oracle) (h : List Event) (v : View St) (evs : List Event) (e : Bool) (v' : View St) :
    Prop :=
  if v.eof = false then
    evs = [(readCall v.len).event (oracle.answer h (readCall v.len))] ∧ e = false ∧ v'.pos = v.pos ∧
      v'.st = v.st ∧ ReadStep (oracle.answer h (readCall v.len)) v v'
  else if v.pos = v.len then evs = [stopEvent (exitCall 0)] ∧ e = true
  else match ans v.st v.inp with
    | none => evs = [stopEvent (exitCall 1)] ∧ e = true
    | some (st', w, rest) =>
      evs = [(writeCall w).event (oracle.answer h (writeCall w))] ∧ e = false ∧ v'.eof = v.eof ∧
        v'.st = st' ∧ v'.inp = rest

/-- The program's answers refine the protocol's: from related states they agree on whether a
request parses, on the response and on the input after it, and the states after it are
related. -/
def AnswersRefine {St : Type} (P : Proto) (ans : St → List UInt8 → Option (St × List UInt8 × List UInt8))
    (Rel : St → P.S → Prop) : Prop :=
  ∀ a m bs, Rel a m → match ans a bs, P.answer m bs with
    | none, none => True
    | some (a', w, rest), some (m', w', rest') => w = w' ∧ rest = rest' ∧ Rel a' m'
    | _, _ => False

/-- The view `v` stands for the phase: while reading, the buffer and the length are the phase's,
no request has been served and the state stands for the initial one; while serving, the state
stands for the phase's and the input left is the phase's. -/
def Stands {St : Type} (P : Proto) (Rel : St → P.S → Prop) (v : View St) : Phase P.S → Prop
  | .reading buf len => v.Ok ∧ v.eof = false ∧ v.pos = 0 ∧ Rel v.st P.init ∧ v.len = len ∧
      len < 256 ∧ v.buf = buf
  | .serving m bs => v.Ok ∧ v.eof = true ∧ Rel v.st m ∧ v.inp = bs

theorem read_moves {St : Type} {P : Proto} {Rel : St → P.S → Prop}
    {ans : St → List UInt8 → Option (St × List UInt8 × List UInt8)} {oracle : Oracle}
    {h evs : List Event} {e : Bool} {v v' : View St} {buf : List UInt8} {len : Nat}
    (hR : Stands P Rel v (.reading buf len)) (hok' : v'.Ok) (hS : StepSpec ans oracle h v evs e v') :
    0 < evs.length ∧ evs.length ≤ 1 ∧ P.machine.Moves oracle h (.reading buf len) evs e
      (Stands P Rel v') := by
  obtain ⟨hok, heof, hpos, hst, rfl, hlen, rfl⟩ := hR
  simp only [StepSpec, heof, ite_true] at hS
  obtain ⟨rfl, rfl, hpos', hst', hbuf, hstop, hgo⟩ := hS
  refine ⟨by simp, by simp, [(readCall v.len, oracle.answer h (readCall v.len))], _,
    .cons ⟨rfl, rfl⟩ (.nil _), ⟨rfl, trivial⟩, fun _ => ⟨rfl, ?_⟩, fun h => nomatch h⟩
  generalize oracle.answer h (readCall v.len) = a at hbuf hstop hgo ⊢
  have hbl : v.buf.length = 256 := hok.1
  have hpre : ∀ k, k ≤ v.len → v'.buf.take k = v.buf.take k := by
    intro k hk
    simp [hbuf, Flat.splice, List.take_append, List.take_take, Nat.min_eq_left hk, hbl,
      show k - min v.len 256 = 0 by omega]
  simp only [Proto.after, List.headD_eq_head?_getD]
  rw [← hst'] at hst
  by_cases hs : a.result.toNat = 0 ∨ 256 - v.len < a.result.toNat
  · obtain ⟨hl', he'⟩ := hstop hs
    simp only [hs, ↓reduceIte]
    exact ⟨hok', he', hst, by simp [View.inp, hpos', hpos, hl', hpre _ (Nat.le_refl _)]⟩
  · obtain ⟨hl', he'⟩ := hgo hs
    simp only [hs, ↓reduceIte]
    by_cases hfull : v.len + a.result.toNat = 256
    · simp only [hfull, ↓reduceIte]
      exact ⟨hok', by simp [he', hfull], hst, by simp [View.inp, hpos', hpos, hl', hfull, hbuf]⟩
    · simp only [hfull, ↓reduceIte]
      exact ⟨hok', by simp [he', hfull], hpos' ▸ hpos, hst, by omega, by omega, hbuf⟩

theorem serve_moves {St : Type} {P : Proto} {Rel : St → P.S → Prop}
    {ans : St → List UInt8 → Option (St × List UInt8 × List UInt8)}
    (href : AnswersRefine P ans Rel) {oracle : Oracle}
    {h evs : List Event} {e : Bool} {v v' : View St} {m : P.S} {bs : List UInt8}
    (hR : Stands P Rel v (.serving m bs)) (hok' : v'.Ok) (hS : StepSpec ans oracle h v evs e v') :
    0 < evs.length ∧ evs.length ≤ 1 ∧ P.machine.Moves oracle h (.serving m bs) evs e
      (Stands P Rel v') := by
  obtain ⟨hok, heof, hst, rfl⟩ := hR
  simp only [StepSpec, heof, Bool.true_eq_false, ite_false] at hS
  by_cases hpos : v.pos = v.len
  · simp only [hpos, ↓reduceIte] at hS
    obtain ⟨rfl, rfl⟩ := hS
    have hi : v.inp = [] := List.drop_eq_nil_of_le (by simp [hpos]; omega)
    exact ⟨by simp, by simp, [], _, .nil _, trivial, fun h => (nomatch h),
      fun _ => ⟨exitCall 0, by simp [Proto.machine, AbsMachine.ofFn, Proto.next, hi], rfl⟩⟩
  simp only [hpos, ↓reduceIte] at hS
  have hne : v.inp ≠ [] := by
    intro e
    have := congrArg List.length e
    simp [View.inp] at this; have := hok.1; have := hok.2.1; have := hok.2.2; omega
  have hr := href v.st m v.inp hst
  revert hS hr
  cases ans v.st v.inp with
  | none =>
    cases hp : P.answer m v.inp with
    | some x => intro _ hr; exact hr.elim
    | none =>
      intro hS _
      obtain ⟨rfl, rfl⟩ := hS
      exact ⟨by simp, by simp, [], _, .nil _, trivial, fun h => (nomatch h),
        fun _ => ⟨exitCall 1, by simp [Proto.machine, AbsMachine.ofFn, Proto.next, hne, hp], rfl⟩⟩
  | some x =>
    obtain ⟨a', w, rest⟩ := x
    cases hp : P.answer m v.inp with
    | none => intro _ hr; exact hr.elim
    | some y =>
      obtain ⟨m', w', rest'⟩ := y
      intro hS hr
      obtain ⟨rfl, rfl, hrel⟩ := hr
      obtain ⟨rfl, rfl, heof', hst', hrest⟩ := hS
      refine ⟨by simp, by simp, [(writeCall w, oracle.answer h (writeCall w))], _,
        .cons ⟨by simp [Proto.next, hne, hp], rfl⟩ (.nil _), ⟨rfl, trivial⟩, fun _ => ⟨rfl, ?_⟩,
        fun h => nomatch h⟩
      simp only [Proto.after, hp]
      exact ⟨hok', heof', hst' ▸ hrel, hrest⟩

/-- A simulation of the protocol's machine by a program whose step does what `StepSpec` says of
its view, from the contracts of `init` and `step`, which keep the program's invariant `Inv`:
`init` appends no events and leaves a view of the initial phase, and a step keeps the invariant.
Each step makes exactly one call. -/
def simulation {St : Type} (P : Proto) {p : Program} (Inv : p.State.carrier → Prop)
    (view : p.State.carrier → View St)
    (ans : St → List UInt8 → Option (St × List UInt8 × List UInt8)) (Rel : St → P.S → Prop)
    (href : AnswersRefine P ans Rel) (hok : ∀ r, Inv r → (view r).Ok)
    {Ei : Oracle → p.State.carrier → List Event → Bool → Prop}
    {Es : Oracle → p.State.carrier → List Event → List Event → Bool → p.State.carrier → Prop}
    (hinit : ∀ oracle r evs e, Ei oracle r evs e →
      evs = [] ∧ e = false ∧ Inv r ∧ Stands P Rel (view r) (.reading (List.replicate 256 0) 0))
    (hstep : ∀ oracle r h evs e r', Es oracle r h evs e r' → Inv r →
      Inv r' ∧ StepSpec ans oracle h (view r) evs e (view r')) :
    p.Simulation P.machine Ei Es where
  R r symTab := Inv r ∧ Stands P Rel (view r) symTab
  pace0 := 0
  pace := 1
  init oracle r evs e hi := by
    obtain ⟨rfl, rfl, hI, hR⟩ := hinit oracle r evs e hi
    exact ⟨Nat.le_refl _, [], _, .nil _, trivial, fun _ => ⟨rfl, hI, hR⟩, fun h => nomatch h⟩
  step oracle r symTab h evs e r' hR hE := by
    obtain ⟨hI', hS⟩ := hstep oracle r h evs e r' hE hR.1
    have mono : ∀ {Q Q' : Phase P.S → Prop}, (∀ symTab, Q symTab → Q' symTab) → ∀ {symTab e},
        P.machine.Moves oracle h symTab evs e Q → P.machine.Moves oracle h symTab evs e Q' := by
      intro Q Q' hQ symTab e ⟨as, symTab', hr, ha, h1, h2⟩
      exact ⟨as, symTab', hr, ha, fun he => ⟨(h1 he).1, hQ _ (h1 he).2⟩, h2⟩
    cases symTab with
    | reading buf len =>
      obtain ⟨h1, h2, hm⟩ := read_moves hR.2 (hok r' hI') hS
      exact ⟨h1, h2, mono (fun symTab h => ⟨hI', h⟩) hm⟩
    | serving m bs =>
      obtain ⟨h1, h2, hm⟩ := serve_moves href hR.2 (hok r' hI') hS
      exact ⟨h1, h2, mono (fun symTab h => ⟨hI', h⟩) hm⟩

/-- A program whose step does what `StepSpec` says refines the protocol's machine, and for every
oracle its trace after `n` steps is the first `n` events of the protocol's whole trace. -/
theorem refines_events {St : Type} (P : Proto) (hsh : P.Shrinks) {p : Program}
    (Inv : p.State.carrier → Prop) (view : p.State.carrier → View St)
    (ans : St → List UInt8 → Option (St × List UInt8 × List UInt8)) (Rel : St → P.S → Prop)
    (href : AnswersRefine P ans Rel) (hok : ∀ r, Inv r → (view r).Ok)
    {Ei : Oracle → p.State.carrier → List Event → Bool → Prop}
    {Es : Oracle → p.State.carrier → List Event → List Event → Bool → p.State.carrier → Prop}
    (hinit : ∀ oracle r evs e, Ei oracle r evs e →
      evs = [] ∧ e = false ∧ Inv r ∧ Stands P Rel (view r) (.reading (List.replicate 256 0) 0))
    (hstep : ∀ oracle r h evs e r', Es oracle r h evs e r' → Inv r →
      Inv r' ∧ StepSpec ans oracle h (view r) evs e (view r'))
    (hr : ∀ oracle n, p.Reach (Ei oracle) (Es oracle) n (p.run oracle n)) :
    p.Refines P.machine ∧ ∀ oracle n, p.events oracle n = (P.trace oracle).take n := by
  let S := simulation P Inv view ans Rel href hok hinit hstep
  have href' := S.refines hr
  refine ⟨href', fun oracle n => ?_⟩
  obtain ⟨hacc, hcomp, hlive⟩ := href' oracle n
  have hle : (p.events oracle n).length ≤ n := by
    simpa [S, simulation] using S.events_length_le hr oracle n
  have hp := (P.machine_det).prefix hacc (P.trace_complete hsh oracle)
  cases hx : p.halted oracle n
  · rw [List.prefix_iff_eq_take.mp hp, Nat.le_antisymm hle (hlive hx)]
  · have he := (P.machine_det).complete_eq (hcomp hx) (P.trace_complete hsh oracle)
    rw [he, List.take_of_length_le (he ▸ hle)]

/-- A server whose state is the protocol's answers as the protocol does. -/
theorem AnswersRefine.eq (P : Proto) : AnswersRefine P P.answer Eq := by
  intro a m bs h
  subst h
  cases P.answer a bs with
  | none => trivial
  | some x => exact ⟨rfl, rfl, rfl⟩

/-! ## Answers by formats -/

/-- The answer of a server whose requests are values of `fq` and responses values of `fr`: the
request is `Fmt.parse fq` of the input, `serve` answers its value from the state, and the
response's bytes are `Fmt.write fr` of the answer. -/
def fmtAnswer {St : Type} (fq fr : Fmt) (serve : St → Val → St × Val) (a : St) (bs : List UInt8) :
    Option (St × List UInt8 × List UInt8) :=
  match fq.parse bs with
  | none => none
  | some (v, rest) => some ((serve a v).1, fr.write (serve a v).2, rest)

/-- What a handler's code did at `pos` in the bytes `B`, against `fmtAnswer` from the state `a`:
when no request parses, its result `n` is 0; otherwise `n` is the length of the response, the
state after it is `a'`, `out'` is `out` with the response written at its start, and `pos'` is the
position after the request. -/
def Handled {St : Type} {M : Nat} (fq fr : Fmt) (serve : St → Val → St × Val) (B : List UInt8)
    (pos : UInt64) (a : St) (n pos' : UInt64) (a' : St) (out out' : Slots UInt8 M) : Prop :=
  match fmtAnswer fq fr serve a (B.drop pos.toNat) with
  | none => n = 0
  | some (a'', w, rest) => n.toNat = w.length ∧ w ≠ [] ∧ a' = a'' ∧ Writes out out' 0 w ∧
      pos'.toNat + rest.length = B.length

/-- A handler that parsed no request returned 0. -/
theorem Handled.of_stop {St : Type} {M : Nat} {fq fr : Fmt} {serve : St → Val → St × Val}
    {B : List UInt8} {pos p1 pos' : UInt64} {a a' : St} {out out' : Slots UInt8 M} {q : Val}
    (hq : Parsed fq B pos false p1 q) : Handled fq fr serve B pos a 0 pos' a' out out' := by
  simp [Handled, fmtAnswer, Fmt.parse, ParsedT.none_of_false hq]

/-- The contract of a handler from the contracts of the generated parser of the request, of the
handler's model and of the generated writer of the response: the parser read the request `q`, the
model's answer to it is the state `a'` and the response `r`, and the writer wrote `r` at the start
of `out`, which is not empty. -/
theorem Handled.of_contracts {St : Type} {M : Nat} {fq fr : Fmt} {serve : St → Val → St × Val}
    {B : List UInt8} {pos p1 n : UInt64} {a a' : St} {out out' : Slots UInt8 M} {q r : Val}
    (hp : pos.toNat ≤ B.length) (hq : Parsed fq B pos true p1 q)
    (hs : (serve a q).1 = a' ∧ (serve a q).2 = r) (hw : Written fr out out' 0 n r)
    (hne : fr.write r ≠ []) : Handled fq fr serve B pos a n p1 a' out out' := by
  obtain ⟨hP, -, hp1⟩ := hq.ok_eq hp
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨hn, hwr⟩ := hw
  simp only [Handled, fmtAnswer, Fmt.parse, hP, Fmt.write] at hne ⊢
  exact ⟨by simpa using hn, hne, trivial, hwr, by simp; omega⟩

/-- The protocol of `fmtAnswer`, from the state `init`. -/
def fmtProto {St : Type} (fq fr : Fmt) (serve : St → Val → St × Val) (init : St) : Proto :=
  ⟨St, init, fmtAnswer fq fr serve⟩

/-- A description that does not parse the empty input takes at least one byte of the input for
each request. -/
theorem fmtProto_shrinks {St : Type} {fq fr : Fmt} {serve : St → Val → St × Val} {init : St}
    (hnil : fq.parse [] = none) : (fmtProto fq fr serve init).Shrinks := by
  intro m bs m' w rest h
  simp only [fmtProto, fmtAnswer] at h
  split at h
  · cases h
  · rename_i v r hp
    simp only [Option.some.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    obtain ⟨hl, -⟩ := Fmt.parse_consumed hp
    have hw : fq.write v ≠ [] := fun he => by
      have := Fmt.parse_write_nil fq v (Fmt.parse_sound hp).1
      rw [he, hnil] at this
      cases this
    have := List.length_pos_iff.mpr hw
    omega

/-- The input after a request, from the position the handler left. -/
theorem drop_eq_of_length {B pre rest : List UInt8} {p p' : Nat} (hB : B.drop p = pre ++ rest)
    (hp : p' + rest.length = B.length) : B.drop p' = rest := by
  rw [show p' = B.length - rest.length by omega]
  exact drop_of_suffix hB

end Millipede.Format.Serve
