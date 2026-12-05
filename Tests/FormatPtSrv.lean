module

public import Examples.Format.ServeCode
public import Examples.Top.Examples
public import Millipede.Meta.EmitMod
public import Millipede.Meta.FormatGen
public import Millipede.Meta.EmitUnit
public import Millipede.Top.BuildOne
public import Millipede.Top.Statement
public import Millipede.Top.Compile
meta import Examples.Format.ServeCode
meta import Examples.Top.Examples
meta import Millipede.Meta.EmitMod
meta import Millipede.Meta.FormatGen
meta import Millipede.Meta.EmitUnit
meta import Millipede.Top.BuildOne
-- A proof below unfolds functions of these modules.
import all Examples.Format.ServeCode
-- The static cost of a generated parser reads the bodies of the library's parsers.
import all Millipede.Format.Leaves
import all Millipede.Format.Seq
import all Millipede.Format.Code
import all Millipede.Format.Nested
import all Millipede.Format.Field

@[expose] public section

/-!
# A second server over generated formats

The server `ptsrv` keeps the sums of the points it is sent. A request is a one-byte sequence
number and a one-byte operation: 1 adds a point, which is nested with a one-byte length and holds
two two-byte coordinates, and 2 resets the sums. Each response is the request's sequence number
and the two sums, of four bytes each, after the request. The sums are kept modulo 2 ^ 32.

The server is built like the key-value server: it reads its whole input into 256 bytes, answers
one request per step, and exits with 0 at the end of the input and with 1 at the first request
that does not parse. Its only proof of its own is the handler's: `pserve` answers a request value
as the model `ptServe` does, and `phandle`, which calls the generated parser and writer around it,
meets `Serve.Handled` by `Handled.of_contracts`. The theorem proved once for every such server,
`Serve.refines_events`, then gives its trace for every oracle (`ptsrv_events`): the reads, a write
of `Fmt.write prespFmt` of the model's answer to each request that `Fmt.parse preqFmt` decodes,
and the exit. Building this file writes `.lake/ptsrv-x64`, which
`scripts/check/format-check.sh` runs against a reference written in Python.
-/

namespace Millipede.Tests.PtSrv

open Millipede Millipede.Format Millipede.Format.Serve Std.WP

set_option experimental.vcgen true

/-! ## The messages -/

/-- A point. -/
structure Pt where
  x : UInt64
  y : UInt64
deriving Data

mp format ptFmt for Pt := (x : uint 2 big, y : uint 2 big)

/-- A request. -/
structure PReq where
  seq : UInt64
  op : UInt64
  pt : Pt
deriving Data

/-- A request: a sequence number, then an operation: 1 adds the point nested with a one-byte
length, 2 resets the sums. -/
mp format preqFmt for PReq :=
  (seq : uint 1 big,
   op : union 1 big
     | 1 => (pt : sized 1 big 4 Pt)
     | 2 => ())

/-- A response. -/
structure PResp where
  seq : UInt64
  sx : UInt64
  sy : UInt64
deriving Data

/-- A response: the request's sequence number and the two sums. -/
mp format prespFmt for PResp := (seq : uint 1 big, sx : uint 4 big, sy : uint 4 big)

example : preqFmt = .pair (.uint 1 .big)
    (.union 1 .big (.arm 1 (.sized 1 .big 4 ptFmt) (.arm 2 .unit .noArm))) := rfl
example : prespFmt = .pair (.uint 1 .big) (.pair (.uint 4 .big) (.uint 4 .big)) := rfl

-- The step bounds of the request's and the response's code, from their descriptions.
mp format steps PReq
mp format steps PResp

/-! ## The model -/

/-- The answer to a request value from the sums `(sx, sy)`: the sums after it and the response's
value. -/
def ptServe : Nat × Nat → Val → (Nat × Nat) × Val
  | (sx, sy), .pair (.num seq) (.tag 1 (.pair (.num x) (.num y))) =>
    (((sx + x) % 2 ^ 32, (sy + y) % 2 ^ 32),
      .pair (.num seq) (.pair (.num ((sx + x) % 2 ^ 32)) (.num ((sy + y) % 2 ^ 32))))
  | _, .pair (.num seq) (.tag 2 .unit) => ((0, 0), .pair (.num seq) (.pair (.num 0) (.num 0)))
  | st, _ => (st, .unit)

/-- The protocol: the sums, from zero, answered by the formats and `ptServe`. -/
def ptProto : Proto := fmtProto preqFmt prespFmt ptServe (0, 0)

/-! ## The handler -/

/-- The sums. -/
structure Acc where
  sx : UInt64
  sy : UInt64
deriving Data

/-- The sums as numbers. -/
def Acc.model (a : Acc) : Nat × Nat := (a.sx.toNat, a.sy.toNat)

/-- The sums are below 2 ^ 32. -/
def AccOk (a : Acc) : Prop := a.sx.toNat < 2 ^ 32 ∧ a.sy.toNat < 2 ^ 32

/-- A request the server answers: a value of `preqFmt`. -/
def PReqOk (q : PReq) : Prop := preqFmt.ok q.toVal = true

theorem PReqOk.cases {q : PReq} (h : PReqOk q) :
    q.seq.toNat < 256 ∧ ((q.op.toNat = 1 ∧ q.pt.x.toNat < 65536 ∧ q.pt.y.toNat < 65536) ∨
      q.op.toNat = 2) := by
  simp only [PReqOk, PReq.toVal, Pt.toVal, preqFmt, ptFmt, Fmt.ok, Fmt.okT] at h
  by_cases h1 : q.op.toNat = 1
  · simp [h1, Fmt.okT] at h; omega
  by_cases h2 : q.op.toNat = 2
  · simp [h2, Fmt.okT] at h; omega
  · simp [h1, h2] at h

set_option mp.autoSpec false in
/-- Answer the request `q` from the sums `acc` into `resp`. -/
mp def pserve (acc : &mut Acc) (q : &PReq) (resp : &mut PResp)
    requires AccOk acc ∧ PReqOk q
    ensures AccOk acc' ∧ prespFmt.ok resp'.toVal ∧
      (acc'.model, resp'.toVal) = ptServe acc.model q.toVal : Unit := do
  resp.seq := q.seq
  if q.op == 1 then
    acc.sx := (acc.sx +% q.pt.x) % 4294967296
    acc.sy := (acc.sy +% q.pt.y) % 4294967296
  else
    acc.sx := 0
    acc.sy := 0
  resp.sx := acc.sx
  resp.sy := acc.sy

mp prove pserve.spec := by
  intro acc q resp
  vcgen [pserve]
  all_goals rename_i hpre hop1
  all_goals obtain ⟨⟨_hsx, _hsy⟩, hq⟩ := hpre
  all_goals obtain ⟨hseq, hop⟩ := hq.cases
  all_goals dsimp only
  case vc1 =>
    have h1 : q.op.toNat = 1 := by simp [hop1]
    obtain ⟨-, _hx, _hy⟩ := hop.resolve_right (by omega)
    simp only [AccOk, Acc.model, PResp.toVal, PReq.toVal, Pt.toVal, h1, ↓reduceIte, ptServe,
      prespFmt, Fmt.ok, Fmt.okT, UInt64.toNat_mod, UInt64.toNat_add, UInt64.reduceToNat]
    refine ⟨⟨by omega, by omega⟩, by simp; omega, by simp⟩
  case vc2 =>
    have h2 : q.op.toNat = 2 := by
      have : q.op.toNat ≠ 1 := fun e => hop1 (UInt64.toNat_inj.mp (by simpa using e))
      omega
    simp [AccOk, Acc.model, PResp.toVal, PReq.toVal, h2, ptServe, prespFmt, Fmt.ok, Fmt.okT]; omega

/-- A response's value is within the bound of its writer. -/
theorem PResp.bound (r : PResp) : r.Bound := trivial

set_option mp.autoSafe false in
set_option mp.autoSpec false in
/-- The handler's state, which it takes as one record: the position of the next request, the
sums, and the current request and response. -/
structure PState where
  /-- The position of the next request in the input. -/
  pos : UInt64
  /-- The sums. -/
  acc : Acc
  /-- The request being answered. -/
  req : PReq
  /-- The response being written. -/
  resp : PResp
deriving Data

set_option mp.autoSafe false in
set_option mp.autoSpec false in
/-- Answer the request at `st.pos` in `s` from the sums `st.acc`, and write the response at the
start of `out`; the result is the response's length, or 0 when no request parses. -/
mp def phandle (s : &[UInt8; 256]) (st : &mut PState) (out : &mut [UInt8; 64])
    requires st.pos ≤ s.len ∧ AccOk st.acc ∧ 9 ≤ out.len
    ensures AccOk st'.acc ∧ result ≤ 9 ∧ (result ≠ 0 → st'.pos ≤ s.len) ∧
      Handled preqFmt prespFmt ptServe (Slots.bytes s s.len) st.pos st.acc.model result st'.pos
        st'.acc.model out out' : UInt64 := do
  let ok := PReq.parseAt (&s) (&mut st.pos) (&mut st.req)
  if !ok then return 0
  pserve (&mut st.acc) (&st.req) (&mut st.resp)
  let mut p : UInt64 := 0
  PResp.writeAt (&mut out) (&mut p) (&st.resp)
  p

/-- A request that `PReq.parseAt` accepted is one the server answers. -/
theorem PReq.parseAt_ok {N : Nat} {hN : N < 2 ^ 32} {s : Slots UInt8 N} {sl pos : UInt64} {q : PReq}
    (hpre : pos.toNat ≤ sl.toNat ∧ sl.toNat ≤ N ∧ ∀ k < sl.toNat, s.isFull k = true)
    (h : (PReq.parseAt N hN s sl pos q).run.fst = true) :
    PReqOk (PReq.parseAt N hN s sl pos q).run.snd.fst := by
  have hp := PReq.parseAt.post N hN s sl pos q hpre
  rw [h] at hp
  exact hp.1.okT (by simpa using hpre.1)

mp prove phandle.safe := by
  mp_auto [PReq.parseAt_ok, prespFmt_maxSize, PResp.bound]

/-- The bytes of every response are nine. -/
theorem presp_write_length (r : PResp) : (prespFmt.write r.toVal).length = 9 := by
  simp [prespFmt, PResp.toVal, Fmt.write, Fmt.writeT]

mp prove phandle.spec := by
  intro s sl st out ol
  vcgen [phandle]
  all_goals try dsimp only at *
  case vc1 hpre => exact ⟨hpre.1.1, hpre.2.1.1, hpre.2.1.2⟩
  case vc2 hpre ok q' p' _ hpost hfl =>
    subst hfl
    exact ⟨hpre.1.2.1, by simp, by simp, Handled.of_stop hpost.1⟩
  case vc3 hpre ok q' p' _ hpost hfl =>
    have hok : ok = true := by simpa using hfl
    subst hok
    exact ⟨hpre.1.2.1, hpost.1.okT (by simpa using hpre.1.1)⟩
  case vc4 hpre ok q' p' _ hpost hfl _ resp' acc' _ hserve =>
    have := hpre.1.2.2
    exact ⟨⟨by simp [prespFmt_maxSize]; omega, PResp.bound _⟩, hpre.2.2⟩
  case vc5 hpre ok q' p' _ hpost hfl _ resp' acc' _ hserve _ p'' out' _ hw =>
    have hok : ok = true := by simpa using hfl
    subst hok
    obtain ⟨hacc', -, heq⟩ := hserve
    obtain ⟨⟨hn, hwr⟩, -⟩ := hw
    have hl := presp_write_length resp'
    simp only [Fmt.write] at hl
    simp only [UInt64.toNat_zero, Nat.zero_add] at hn
    refine ⟨hacc', by omega, fun _ => (hpost.2 rfl).1, ?_⟩
    refine Handled.of_contracts (by simpa using hpre.1.1) hpost.1
      ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩ ⟨by simpa using hn, hwr⟩ ?_
    apply List.ne_nil_of_length_pos
    simp only [Fmt.write] at hl ⊢
    omega

/-! ## The server -/

/-- The server's root: the input read so far and its length, whether the input has ended, the
handler's state, and the output buffer. -/
structure PSrv where
  inb : Arr UInt8 256
  inLen : UInt64
  eof : UInt64
  st : PState
  out : Arr UInt8 64
deriving Data

/-- The bounds the server keeps. -/
def PInv (r : PSrv) : Prop := r.inLen.toNat ≤ 256 ∧ r.st.pos.toNat ≤ r.inLen.toNat ∧ AccOk r.st.acc

/-- The root as the protocol sees it. -/
def view (r : PSrv) : View (Nat × Nat) :=
  ⟨r.inb.toList, r.inLen.toNat, r.st.pos.toNat, decide (r.eof ≠ 0), r.st.acc.model⟩

theorem view_ok {r : PSrv} (h : PInv r) : (view r).Ok := ⟨by simp [view], h.1, h.2.1⟩

set_option mp.autoSafe false in
set_option mp.autoSpec false in
/-- One step: read until the input ends, then answer one request; exit with 0 at the end of the
input and with 1 at a malformed request. Its contract keeps the bounds `PInv` and is one step of
the protocol, `Serve.StepSpec`. -/
mp def pStep (r : &mut PSrv) requires PInv r
    ensures PInv r' ∧ StepSpec (fmtAnswer preqFmt prespFmt ptServe) oracle history (view r) events
      exited (view r') : Unit := do
  if r.eof == 0 then fill (&mut r.inb) (&mut r.inLen) (&mut r.eof)
  else if r.st.pos == r.inLen then
    let _ := srvExit 0
  else
    let n := r.inLen
    let m := phandle (&r.inb[0...<n.toUsize]) (&mut r.st) (&mut r.out[0...<64])
    if m == 0 then
      r.st.pos := n
      let _ := srvExit 1
    else
      let _ := srvWrite 1 (&r.out[0...<m.toUsize])

/-- The precondition of `phandle` in a step of the server. -/
theorem handle_pre {r : PSrv} (h : PInv r) :
    (r.st.pos.toNat ≤ r.inLen.toNat ∧ AccOk r.st.acc ∧ 9 ≤ (64 : UInt64).toNat) ∧
      (r.inLen.toNat ≤ 256 ∧ ∀ k < r.inLen.toNat, (vview r.inb 0 r.inLen.toNat).isFull k = true) ∧
      (64 : UInt64).toNat ≤ 64 ∧ ∀ k < (64 : UInt64).toNat, (vview r.out 0 64).isFull k = true := by
  obtain ⟨hl, hp, hacc⟩ := h
  simp only [vview_isFull, UInt64.reduceToNat]
  exact ⟨⟨hp, hacc, by decide⟩, ⟨hl, fun k hk => by simp; omega⟩, by decide, fun k hk => by simp; omega⟩

/-- A response fits the output buffer. -/
theorem handle_le {r : PSrv} (h : PInv r) :
    (phandle (vview r.inb 0 r.inLen.toNat) r.inLen r.st (vview r.out 0 64) 64).run.fst.toNat ≤ 64 := by
  have := (phandle.post (vview r.inb 0 r.inLen.toNat) r.inLen r.st
    (vview r.out 0 64) 64 (handle_pre h)).2.1
  omega

mp prove pStep.safe := by
  mp_safe [pStep, fill.Safe', fill.req, phandle.Safe', phandle.req, phandle.exp_denote, Lens.fst,
    Lens.snd] using fill.Safe', phandle.Safe' grind [PInv, AccOk, handle_le, phandle.post]

#guard_msgs (drop info) in
mp prove pStep.spec := by
  intro oracle r; mp_history; rename_i hinv
  vcgen [pStep]
  all_goals subst_vars
  case vc1 heof =>
    refine ⟨fun _ => ⟨hinv.1, fun x evs e hE => ?_⟩, fun h => absurd h (by simp)⟩
    obtain ⟨rfl, rfl, h1, h2, hR⟩ := hE
    simp only [binderNameHint]; vcgen
    have := hinv.2.1
    have heof' : r.eof = 0 := by simpa using heof
    refine ⟨_, rfl, ⟨h2, by dsimp only; omega, hinv.2.2⟩, ?_⟩
    simp only [StepSpec, view, heof', ne_eq, not_true_eq_false, decide_false, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, hR.view (p := r.st.pos.toNat) (p' := r.st.pos.toNat) (s := r.st.acc.model) (s' := r.st.acc.model) heof'⟩
  case vc2 heof hpos =>
    refine ⟨_, rfl, hinv, ?_⟩
    have heof' : r.eof ≠ 0 := by simpa using heof
    simp [StepSpec, view, heof', hpos]; rfl
  all_goals
    rename_i heof hpos hm
    have hh := phandle.post _ r.inLen r.st _ 64 (handle_pre hinv)
    generalize (phandle (vview r.inb 0 r.inLen.toNat) r.inLen r.st
      (vview r.out 0 64) 64).run = R at hh hm ⊢
    obtain ⟨n, out', resp', acc', q', pos', u⟩ := R
    obtain ⟨hacc', hle, hpos', hH⟩ := hh
    simp only [Slots.bytes_vview r.inb hinv.1, Handled] at hH
    have heof' : r.eof ≠ 0 := by simpa using heof
    have hpos'' : r.st.pos.toNat ≠ r.inLen.toNat := fun e => hpos (UInt64.toNat_inj.mp e)
    dsimp only at hm hpos' hle ⊢
    simp only [StepSpec, view, View.inp, heof', hpos'', ne_eq, not_false_eq_true, decide_true,
      Bool.true_eq_false, ↓reduceIte, World.call_mk_exit, World.call_mk_live]
  case vc3 =>
    refine ⟨_, rfl, ⟨hinv.1, by simp, hacc'⟩, ?_⟩
    split
    · exact ⟨rfl, trivial⟩
    · rename_i hk; rw [hk] at hH
      exact absurd (List.eq_nil_of_length_eq_zero (by simp [← hH.1, hm])) hH.2.1
  case vc4 =>
    refine ⟨_, rfl, ⟨hinv.1, hpos' hm, hacc'⟩, ?_⟩
    split
    · rename_i hk; rw [hk] at hH; exact absurd hH hm
    · rename_i st w rest hk
      rw [hk] at hH
      obtain ⟨hn, hne, rfl, hw, hrest⟩ := hH
      simp only [fmtAnswer] at hk
      split at hk
      · cases hk
      · rename_i v rest' hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨-, rfl, rfl⟩ := hk
        refine ⟨?_, by trivial, by trivial, by trivial, ?_⟩
        · rw [vrange, List.drop_zero, hn, vunview_take hw (by omega) (by decide)]; rfl
        · obtain ⟨-, pre, he, -⟩ := Fmt.parse_sound hp
          exact drop_eq_of_length he hrest

-- From a halted world the contract of `fill`, which is about events, says nothing of the
-- buffer, so the bounds are proved with `fill` unfolded and the contract of the handler.
mp prove pStep.halt := by
  intro oracle r
  have hpre := handle_pre (r := r)
  vcgen [pStep, fill]
  all_goals
    have hh := phandle.post _ r.inLen r.st _ 64 (hpre ‹PInv r ∧ _›.1)
    grind [PInv]

/-- The empty request and response. -/
mp def preq0 : PReq := { seq := 0, op := 0, pt := { x := 0, y := 0 } }
mp def presp0 : PResp := { seq := 0, sx := 0, sy := 0 }

set_option mp.autoSpec false in
/-- The initial root. -/
mp def pInit ensures PInv result : PSrv :=
  { inb := Vector.replicate 256 0, inLen := 0, eof := 0,
    st := { pos := 0, acc := { sx := 0, sy := 0 }, req := preq0, resp := presp0 },
    out := Vector.replicate 64 0 }

mp prove pInit.spec := by
  vcgen [pInit, preq0, presp0]
  simp only [PInv, AccOk]
  exact ⟨by decide, by decide, by decide, by decide⟩

mp program ptsrv (root : PSrv) init pInit step pStep invariant PInv

example : ptsrv.Safe := ptsrv.safe

#eval Mod.writeOne (mp_lib_src% ptsrv) ".lake/ptsrv-x64"

/-! ## The trace -/

/-- Every request takes at least one byte. -/
theorem ptProto_shrinks : ptProto.Shrinks :=
  fmtProto_shrinks (fq := preqFmt) (fr := prespFmt) (serve := ptServe) (init := (0, 0)) (by decide)

/-- The server refines the protocol's machine, and for every oracle its trace after `n` steps is
the first `n` events of `ptProto.trace oracle`: the reads, a write of `Fmt.write prespFmt` of
`ptServe`'s answer to each request that `Fmt.parse preqFmt` decodes, and the exit. Its proof is
the theorem proved once for every server over formats, from the contracts of `pInit` and
`pStep`. -/
theorem ptsrv_refines : ptsrv.Refines ptProto.machine ∧
    ∀ oracle n, ptsrv.events oracle n = (ptProto.trace oracle).take n :=
  refines_events (Ei := ptsrv.initRel) (Es := ptsrv.stepRel) ptProto ptProto_shrinks
    PInv view ptProto.answer Eq
    (AnswersRefine.eq ptProto) (fun _ h => view_ok h)
    (fun oracle r evs e hi => by
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨rfl, rfl, pInit.post, view_ok pInit.post, rfl, rfl, rfl, rfl, by decide, rfl⟩)
    (fun oracle r h evs e r' hE hI => hE hI)
    ptsrv.reach

/-- For every oracle, the trace of `ptsrv` after `n` steps is the first `n` events of its whole
trace. -/
theorem ptsrv_events (oracle : Oracle) (n : Nat) : ptsrv.events oracle n = (ptProto.trace oracle).take n :=
  ptsrv_refines.2 oracle n

/-- Every trace that bytes sound for the pass-through server show is accepted by
its protocol's machine, and the machine never gets stuck. -/
theorem ptsrv_behaviour {b : ByteArray} (hb : SoundFor x64Linux ptsrv b.data.toList) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ (∀ k, ptProto.machine.Accepts oracle (m.trace k)) ∧
        ∀ n, ∃ k, n ≤ (m.trace k).length ∨ ptProto.machine.Complete oracle (m.trace k) :=
  hb.refines ptsrv_refines.1

end Millipede.Tests.PtSrv
