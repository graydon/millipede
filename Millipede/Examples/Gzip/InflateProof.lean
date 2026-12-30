module

public import Millipede.Examples.Gzip.Inflate

/-!
# End-to-end correctness of the DEFLATE decoder

This module joins `Deflate.start` and repeated calls to `Deflate.inflate` into whole-stream
decoders and proves them against `Deflate.Spec.inflate`. `inflate_step_correct` turns one call
of `Deflate.inflate` into a transition of the abstract `Phase` machine. `run` drives `inflate`
within a fixed `98304`-byte window, while `runSliding` copies the last `32768` bytes to the front
whenever the window nears capacity so streams of any length decode.

`inflate_run_correct` proves that `run` agrees with `Spec.inflate` when the decompressed stream
stays within `98046` bytes (`98304 - 258`). `inflate_runSliding_correct` proves full equivalence
between `runSliding` and `Spec.inflate` on every byte slice: both succeed on the exact same
inputs and produce the same decompressed bytes and remaining bit stream.
-/

@[expose] public section

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-! ## Windows, state invariants, and bit streams -/

/-- A cursor window spanning all bytes of `src`. -/
def sliceWindow (src : Slice UInt8) : Window 0 src.len :=
  ⟨0, src.len, Nat.le_refl _, Nat.zero_le _, Nat.le_refl _, src.bounded⟩

/-- Re-wrap a sub-window returned by `inflate` back into `Window 0 src.len`. -/
def repackReader (src : Slice UInt8) {c : Window 0 src.len} (c' : Window c.lo c.hi) :
    Window 0 src.len :=
  ⟨c'.lo, c'.hi, by
    have := c.inside
    have := c'.inside
    omega⟩

@[simp]
theorem repackReader_rest (src : Slice UInt8) {c : Window 0 src.len} (c' : Window c.lo c.hi) :
    Window.rest src (repackReader src c') = Window.rest src c' :=
  rfl

@[simp]
theorem repackReader_lo (src : Slice UInt8) {c : Window 0 src.len} (c' : Window c.lo c.hi) :
    (repackReader src c').lo = c'.lo :=
  rfl

@[simp]
theorem repackReader_hi (src : Slice UInt8) {c : Window 0 src.len} (c' : Window c.lo c.hi) :
    (repackReader src c').hi = c'.hi :=
  rfl

@[simp]
theorem sliceWindow_rest (src : Slice UInt8) : Window.rest src (sliceWindow src) = src.toList := by
  simp [Window.rest, sliceWindow, Slice.len]

/-- Copy the last `32768` active bytes of `win[0 ..< out]` to the front of a fresh window. -/
def slideWin (win : Arr UInt8 98304) (out : Nat) : Arr UInt8 98304 :=
  Arr.ofFn fun i => if h : i < 32768 ∧ out - 32768 + i < 98304 then win[out - 32768 + i]'h.2 else 0

theorem slideWin_get {win : Arr UInt8 98304} {out i : Nat} (ho : 32768 ≤ out) (ho9 : out ≤ 98304)
    (hi : i < 32768) : (slideWin win out)[i]'(by omega) = win[out - 32768 + i]'(by omega) := by
  simp [slideWin, Arr.ofFn, hi, show out - 32768 + i < 98304 by omega]

/-- Empty initial output window. -/
def zeroWin : Arr UInt8 98304 :=
  Arr.ofFn fun _ => 0

/-- Initial empty Huffman table record. -/
def emptyHuffman : Huffman :=
  ⟨Arr.ofFn fun _ => 0, Arr.ofFn fun _ => 0, Arr.ofFn fun _ => 0⟩

/-- Initial decoder record with an empty, error-free bit buffer. -/
def initState : Inflate :=
  ⟨⟨modeHeader, false, 0⟩, ⟨0, 0, true⟩,
    ⟨emptyHuffman, emptyHuffman, Arr.ofFn fun _ => 0, lengthCodes, distCodes⟩⟩

@[simp]
theorem bitBuf_stream_init (bytes : List UInt8) :
    BitBuf.stream bytes ⟨0, 0, true⟩ = Spec.bitsOf bytes := by
  simp [BitBuf.stream, BitBuf.toBits, bytesBits_eq_bitsOf]

theorem stateInv_error_iff {b blk k win out p} (hs : StateInv b blk k win out p) :
    p = .error ↔ b.ok = false ∨ blk.mode = modeError := by
  cases hs with
  | header _ hok _ _ hm => simp [hok, hm, modeHeader, modeError]
  | stored _ hok _ _ hm => simp [hok, hm, modeStored, modeError]
  | codes _ hok _ _ hm => simp [hok, hm, modeCodes, modeError]
  | done _ hok _ _ hm => simp [hok, hm, modeEnd, modeError]
  | error _ _ _ herr => exact ⟨fun _ => herr, fun _ => rfl⟩

theorem stateInv_done_iff {b blk k win out p} (hs : StateInv b blk k win out p) :
    (∃ h, p = .done h) ↔ b.ok = true ∧ blk.mode = modeEnd := by
  cases hs with
  | header _ hok _ _ hm => simp [hm, modeHeader, modeEnd]
  | stored _ hok _ _ hm => simp [hm, modeStored, modeEnd]
  | codes _ hok _ _ hm => simp [hm, modeCodes, modeEnd]
  | done _ hok _ _ hm => exact ⟨fun _ => ⟨hok, hm⟩, fun _ => ⟨_, rfl⟩⟩
  | error _ _ _ herr =>
    constructor
    · rintro ⟨_, h⟩
      cases h
    · rintro ⟨hok, hm⟩
      rcases herr with h | h <;> simp [hok, hm, modeEnd, modeError] at h

theorem stepOut_added {p p' win' out out' b' blk' k'} (hs : StateInv b' blk' k' win' out' p')
    (hne : p' ≠ .error) (hstep : Phase.StepOut p p' out out') :
    out ≤ out' ∧ p'.hist = p.hist ++ (win'.toList.take out').drop out := by
  have hwin : WindowMatches p'.hist out' win' := by
    cases hs with
    | header hw _ hk _ _ hwm => simpa [Phase.hist] using hwm
    | stored hw _ _ _ hm _ _ hwm => simpa [Phase.hist] using hwm
    | codes hw _ _ _ hm _ _ hwm => simpa [Phase.hist] using hwm
    | done hw _ hk _ _ hwm => simpa [Phase.hist] using hwm
    | error => exact absurd rfl hne
  cases p' with
  | error => exact absurd rfl hne
  | _ =>
    obtain ⟨added, hhist, rfl⟩ := hstep
    refine ⟨by omega, ?_⟩
    have hlen := hwin.leLen
    rw [hhist] at hlen hwin ⊢
    have hbytes := hwin.bytes
    simp only [List.length_append] at hbytes hlen
    rw [show p.hist.length + added.length - (out + added.length) = p.hist.length - out by omega,
      List.drop_append_of_le_length (by omega)] at hbytes
    have hdlen : (p.hist.drop (p.hist.length - out)).length = out := by
      simp only [List.length_drop]
      omega
    rw [hbytes, List.drop_append_of_le_length (Nat.le_of_eq hdlen.symm),
      List.drop_of_length_le (Nat.le_of_eq hdlen), List.nil_append]

/-! ## Prefix bounds for specification steps -/

private theorem copy_length_ge (dist : Nat) :
    ∀ (n : Nat) (hist : List UInt8), hist.length ≤ (Spec.copy dist hist n).length
  | 0, _ => Nat.le_refl _
  | n + 1, hist => by
    have h := copy_length_ge dist n (hist ++ [hist.getD (hist.length - dist) 0])
    simp only [Spec.copy] at h ⊢
    simp only [List.length_append, List.length_singleton] at h
    omega

private theorem stored_out_le {bits : List Bool} {out : List UInt8} {d : Spec.Decoded}
    (h : Spec.stored bits out = some d) : out.length ≤ d.out.length := by
  simp only [Spec.stored, Option.bind_eq_bind] at h
  cases h1 : Spec.readBits 16 (Spec.align bits) with
  | none => simp [h1] at h
  | some len =>
    simp only [h1, Option.bind_some] at h
    cases h2 : Spec.readBits 16 len.rest with
    | none => simp [h2] at h
    | some nlen =>
      simp only [h2, Option.bind_some] at h
      split at h
      · cases h3 : Spec.readBytes len.value nlen.rest with
        | none => simp [h3] at h
        | some data =>
          simp [h3] at h
          cases h
          simp
      · cases h

private theorem codes_out_le (lit dist : List Nat) :
    ∀ (fuel : Nat) (bits : List Bool) (out : List UInt8) (d : Spec.Decoded),
      Spec.codes lit dist fuel bits out = some d → out.length ≤ d.out.length
  | 0, _, _, _, h => by simp [Spec.codes] at h
  | fuel + 1, bits, out, d, h => by
    rw [Spec.codes.eq_2] at h
    simp only [Option.bind_eq_bind] at h
    cases hd : Spec.decodeSymbol lit bits with
    | none => simp [hd] at h
    | some sym =>
      simp only [hd, Option.bind_some] at h
      split at h
      · have ih := codes_out_le lit dist fuel sym.rest (out ++ [sym.value.toUInt8]) d h
        simp only [List.length_append, List.length_singleton] at ih
        omega
      · split at h
        · cases h
          simp
        · split at h
          · cases hr1 :
              Spec.readExtra (Spec.lengthBase.getD (sym.value - 257) 0)
                (Spec.lengthExtra.getD (sym.value - 257) 0) sym.rest with
            | none =>
              rw [hr1] at h
              cases h
            | some len =>
              simp only [hr1, Option.bind_some] at h
              cases hd2 : Spec.decodeSymbol dist len.rest with
              | none => simp [hd2] at h
              | some dsym =>
                simp only [hd2, Option.bind_some] at h
                split at h
                · cases hr2 :
                    Spec.readExtra (Spec.distBase.getD dsym.value 0)
                      (Spec.distExtra.getD dsym.value 0) dsym.rest with
                  | none =>
                    rw [hr2] at h
                    cases h
                  | some distv =>
                    simp only [hr2, Option.bind_some] at h
                    split at h
                    · have ih :=
                        codes_out_le lit dist fuel distv.rest (Spec.copy distv.value out len.value)
                          d h
                      exact Nat.le_trans (copy_length_ge _ _ out) ih
                    · cases h
                · cases h
          · cases h

private theorem block_out_le {bits : List Bool} {out : List UInt8} {d : Spec.Decoded}
    (h : Spec.block bits out = some d) : out.length ≤ d.out.length := by
  simp only [Spec.block, Option.bind_eq_bind] at h
  cases hk : Spec.readBits 2 bits with
  | none => simp [hk] at h
  | some kind =>
    simp only [hk, Option.bind_some] at h
    split at h
    · exact stored_out_le h
    · split at h
      · exact codes_out_le (lit := _) (dist := _) (fuel := _) (bits := _) (out := _) (d := _) h
      · split at h
        · cases hd : Spec.dynamicHeader kind.rest with
          | none => simp [hd] at h
          | some dyn =>
            simp only [hd, Option.bind_some] at h
            exact codes_out_le (lit := _) (dist := _) (fuel := _) (bits := _) (out := _) (d := _) h
        · cases h

private theorem blocks_out_le :
    ∀ (fuel : Nat) (bits : List Bool) (out : List UInt8) (d : Spec.Decoded),
      Spec.blocks fuel bits out = some d → out.length ≤ d.out.length
  | 0, _, _, _, h => by simp [Spec.blocks] at h
  | fuel + 1, bits, out, d, h => by
    rw [Spec.blocks.eq_2] at h
    simp only [Option.bind_eq_bind] at h
    cases hf : Spec.readBits 1 bits with
    | none => simp [hf] at h
    | some bfin =>
      simp only [hf, Option.bind_some] at h
      cases hb : Spec.block bfin.rest out with
      | none => simp [hb] at h
      | some d1 =>
        simp only [hb, Option.bind_some] at h
        have h1 := block_out_le hb
        split at h
        · cases h
          exact h1
        · exact Nat.le_trans h1 (blocks_out_le fuel _ _ d h)

private theorem phase_eval_hist_le {p : Phase} {bits : List Bool} {d : Spec.Decoded}
    (hp : p ≠ .error) (he : Phase.eval p bits = some d) : p.hist.length ≤ d.out.length := by
  cases p with
  | error => exact absurd rfl hp
  | done hist =>
    simp only [Phase.eval, Option.some.injEq] at he
    cases he
    simp [Phase.hist]
  | header hist =>
    rw [Phase.eval_header_eq] at he
    exact blocks_out_le _ _ _ d he
  | stored last left hist =>
    simp only [Phase.eval, Option.bind_eq_bind] at he
    cases hr : Spec.readBytes left bits with
    | none => simp [hr] at he
    | some data =>
      simp only [hr, Option.bind_some] at he
      split at he
      · cases he
        simp [Phase.hist]
      · have hle := blocks_out_le _ _ _ d he
        simp only [List.length_append, Phase.hist] at hle ⊢
        omega
  | codes last lit dist hist =>
    simp only [Phase.eval, Option.bind_eq_bind] at he
    cases hc : Spec.codes lit dist (bits.length + 1) bits hist with
    | none => simp [hc] at he
    | some dc =>
      simp only [hc, Option.bind_some] at he
      have h1 :=
        codes_out_le (lit := lit) (dist := dist) (fuel := _) (bits := bits) (out := hist) (d := dc)
          hc
      split at he
      · cases he
        simpa [Phase.hist] using h1
      · exact Nat.le_trans h1 (blocks_out_le _ _ _ d he)

/-! ## Single step and initial state -/

/-- `start initState` produces an initial `StateInv` at `.header []`. -/
theorem stateInv_start (win : Arr UInt8 98304) :
    ∃ u z, start initState = some (u, z) ∧ StateInv z.bits z.block z.codes win 0 (.header []) := by
  obtain ⟨uz, hr, hpost⟩ := Triple.option_some (start.spec initState) trivial
  obtain ⟨u, z⟩ := uz
  simp only [start.Post] at hpost
  obtain ⟨hblk, hbits, hcodes⟩ := hpost
  have hwf : z.bits.Wf := by
    rw [hbits]
    simp [initState, BitBuf.Wf]
  have hok : z.bits.ok = true := by
    rw [hbits]
    rfl
  exact ⟨u, z, hr, .header hwf hok hcodes (by omega) (by rw [hblk]) (WindowMatches.init win)⟩

/-- Outcome of one `Deflate.inflate` step simulating the abstract `Phase` machine.
This is data and proof evidence. -/
private structure InflateStepOutcome (src : Slice UInt8) (c : Window 0 src.len) (r : DecodeRegs)
    (out limit : Nat) (p : Phase) where
  /-- new output cursor position -/
  out' : Nat
  /-- updated reader window -/
  c' : Window c.lo c.hi
  /-- updated decoder registers -/
  r' : DecodeRegs
  /-- next abstract phase -/
  p' : Phase
  /-- `inflate` succeeds with these outputs -/
  hinf :
    inflate src c r.buf r.blk r.codes r.win out limit =
      some (out', c', r'.buf, r'.blk, r'.codes, r'.win)
  /-- `out' ≤ 98304` -/
  hout' : out' ≤ 98304
  /-- state invariant holds at `p'` -/
  hs' : StateInv r'.buf r'.blk r'.codes r'.win out' p'
  /-- window upper bound stays unchanged -/
  hci : c'.hi = c.hi
  /-- output bytes match the phase transition -/
  hstep : Phase.StepOut p p' out out'
  /-- phase evaluation agrees across the step -/
  heval :
    Phase.eval p (BitBuf.stream (Window.rest src c) r.buf) =
      Phase.eval p' (BitBuf.stream (Window.rest src c') r'.buf)
  /-- non-terminal non-error steps strictly decrease the phase measure -/
  hmeas :
    (∀ h, p ≠ .done h) →
      p' ≠ .error →
      Phase.measure p' (BitBuf.stream (Window.rest src c') r'.buf) <
        Phase.measure p (BitBuf.stream (Window.rest src c) r.buf)

/-- Preconditions for one `inflate_step_correct` step. This is proof-only evidence. -/
private structure InflateStepPre (r : DecodeRegs) (out limit : Nat) (p : Phase) : Prop where
  /-- output cursor has room for a maximum 258-byte match below `limit` -/
  outRoom : out + 258 ≤ limit
  /-- `limit` fits inside the 98304-byte window -/
  limitLe : limit ≤ 98304
  /-- abstract phase is not `.error` -/
  neError : p ≠ .error
  /-- state invariant holds before the step -/
  stateInv : StateInv r.buf r.blk r.codes r.win out p

/-- One call to `Deflate.inflate` under `out + 258 ≤ limit ≤ 98304` succeeds and simulates one
step of the abstract `Phase` transition system. -/
private theorem inflate_step_correct {src c out limit p} (r : DecodeRegs)
    (h : InflateStepPre r out limit p) : Nonempty (InflateStepOutcome src c r out limit p) := by
  have hpre : inflate.Pre src c r.buf r.blk r.codes r.win out limit := by
    simp only [inflate.Pre]
    have := h.outRoom
    have := h.limitLe
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨res, hsome, hpost⟩ :=
    Triple.option_some (inflate.spec src c r.buf r.blk r.codes r.win out limit) hpre
  obtain ⟨out', c', rest⟩ := res
  obtain ⟨b', blk', rest2⟩ := rest
  obtain ⟨k', win'⟩ := rest2
  simp only [inflate.Post] at hpost
  obtain ⟨_, hout', hstep⟩ := hpost
  rw [InflateStepPost] at hstep
  obtain ⟨p', hp'⟩ := hstep p h.neError h.stateInv
  obtain ⟨hs', hci, hp2⟩ := hp'
  obtain ⟨hst, hev, hms⟩ := hp2
  exact ⟨⟨out', c', ⟨b', blk', k', win'⟩, p', hsome, hout', hs', hci, hst, hev, hms.1⟩⟩

/-! ## Bounded-window decoder -/

/-- Run up to `fuel` steps of `inflate` in a fixed `98304`-byte window, stopping at `modeEnd`
and returning `none` on error, overflow past `98304 - 258`, or exhausted fuel. -/
noncomputable def runLoop (src : Slice UInt8) :
    Nat →
      Window 0 src.len →
      BitBuf →
      Block → Codes → Arr UInt8 98304 → Nat → Option (List UInt8 × Window 0 src.len × BitBuf)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, c, b, blk, k, win, out =>
    if _h : out + 258 ≤ 98304 then
      match inflate src c b blk k win out 98304 with
      | none => none
      | some (out', c', b', blk', k', win') =>
        let cNext := repackReader src c'
        if !b'.ok || blk'.mode == modeError then none
        else
          if blk'.mode == modeEnd then some (win'.toList.take out', cNext, b')
          else runLoop src fuel cNext b' blk' k' win' out'
    else none

/-- Decode `src` with `start` and `inflate` in a single fixed `98304`-byte window. -/
noncomputable def run (src : Slice UInt8) : Option (List UInt8 × Window 0 src.len × BitBuf) :=
  match start initState with
  | none => none
  | some (_, z) =>
    runLoop src (16 * src.toList.length + 2) (sliceWindow src) z.bits z.block z.codes zeroWin 0

/-- State hypotheses for `inflate_runLoop_sound`. This is proof-only evidence. -/
private structure RunLoopSoundPre (r : DecodeRegs) (out : Nat) (p : Phase) : Prop where
  /-- state invariant holds -/
  stateInv : StateInv r.buf r.blk r.codes r.win out p
  /-- abstract phase is not `.error` -/
  neError : p ≠ .error
  /-- output cursor equals accumulated history length -/
  outEq : out = p.hist.length

private theorem step_not_error {r' : DecodeRegs} {out' : Nat} {p' : Phase}
    (hs' : StateInv r'.buf r'.blk r'.codes r'.win out' p')
    (herr : (!r'.buf.ok || r'.blk.mode == modeError) ≠ true) : p' ≠ .error := by
  intro hpe
  rcases (stateInv_error_iff hs').mp hpe with hb | hm
  · simp [hb] at herr
  · simp [hm] at herr

private theorem stepOut_len_eq {p p' : Phase} {out out' : Nat} (hne : p' ≠ .error)
    (hlen : out = p.hist.length) (hst : Phase.StepOut p p' out out') : out' = p'.hist.length := by
  cases hp' : p' with
  | error => exact absurd hp' hne
  | _ =>
    rw [hp'] at hst
    obtain ⟨_, hhist, hout'⟩ := hst
    rw [hout']
    simp [hhist, hlen]

private theorem inflate_runLoop_sound {src c r out p bytes c' b'} (fuel : Nat)
    (hpre : RunLoopSoundPre r out p)
    (hrun : runLoop src fuel c r.buf r.blk r.codes r.win out = some (bytes, c', b')) :
    Phase.eval p (BitBuf.stream (Window.rest src c) r.buf) =
      some ⟨bytes, BitBuf.stream (Window.rest src c') b'⟩ := by
  induction fuel generalizing c r out p with
  | zero => simp [runLoop] at hrun
  | succ fuel ih =>
    simp only [runLoop] at hrun
    split at hrun
    · rename_i ho
      obtain ⟨s⟩ :=
        inflate_step_correct (src := src) (c := c) (out := out) (limit := 98304) (p := p) r
          ⟨ho, Nat.le_refl _, hpre.neError, hpre.stateInv⟩
      rw [s.hinf] at hrun
      dsimp only at hrun
      by_cases herr : (!s.r'.buf.ok || s.r'.blk.mode == modeError) = true
      · simp [herr] at hrun
      · have hne := step_not_error s.hs' herr
        simp only [herr, Bool.false_eq_true, ↓reduceIte] at hrun
        have heq_len := stepOut_len_eq hne hpre.outEq s.hstep
        by_cases hdone : (s.r'.blk.mode == modeEnd) = true
        · have hm : s.r'.blk.mode = modeEnd := by simpa [beq_iff_eq] using hdone
          have hok : s.r'.buf.ok = true := by
            cases hb : s.r'.buf.ok
            · exfalso
              exact hne ((stateInv_error_iff s.hs').mpr (Or.inl hb))
            · rfl
          obtain ⟨hist', hp'⟩ := (stateInv_done_iff s.hs').mpr ⟨hok, hm⟩
          have hs' := s.hs'
          have heval := s.heval
          rw [hp'] at hs' heval heq_len
          simp only [hdone, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, rfl, rfl⟩
          have hwin' : WindowMatches hist' s.out' s.r'.win := by
            cases hs' with
            | done hw _ hk _ _ hwm => exact hwm
          rw [hwin'.eq_hist (by simpa [Phase.hist] using heq_len), heval]
          rfl
        · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at hrun
          rw [s.heval]
          exact ih ⟨s.hs', hne, heq_len⟩ hrun
    · simp at hrun

/-- Hypotheses for `inflate_runLoop_complete`. This is proof-only evidence. -/
private structure RunLoopCompletePre (src : Slice UInt8) (fuel : Nat) (c : Window 0 src.len)
    (r : DecodeRegs) (out : Nat) (p : Phase) (d : Spec.Decoded) : Prop where
  /-- state invariant holds -/
  stateInv : StateInv r.buf r.blk r.codes r.win out p
  /-- abstract phase is not `.error` -/
  neError : p ≠ .error
  /-- abstract phase is not `.done` -/
  neDone : ∀ h, p ≠ .done h
  /-- output cursor equals accumulated history length -/
  outEq : out = p.hist.length
  /-- phase measure fits below `fuel` -/
  measLt : Phase.measure p (BitBuf.stream (Window.rest src c) r.buf) < fuel
  /-- abstract evaluation succeeds with `d` -/
  evalEq : Phase.eval p (BitBuf.stream (Window.rest src c) r.buf) = some d
  /-- total output fits inside the fixed window with 258-byte headroom -/
  outFits : d.out.length + 258 ≤ 98304

private theorem inflate_runLoop_complete {src c r out p d} (fuel : Nat)
    (hpre : RunLoopCompletePre src fuel c r out p d) :
    ∃ c' b',
      runLoop src fuel c r.buf r.blk r.codes r.win out = some (d.out, c', b') ∧
        BitBuf.stream (Window.rest src c') b' = d.rest := by
  induction fuel generalizing c r out p with
  | zero =>
    have := hpre.measLt
    omega
  | succ fuel
    ih =>
    have hle : p.hist.length ≤ d.out.length := phase_eval_hist_le hpre.neError hpre.evalEq
    have ho : out + 258 ≤ 98304 := by
      have := hpre.outEq
      have := hpre.outFits
      omega
    obtain ⟨s⟩ :=
      inflate_step_correct (src := src) (c := c) (out := out) (limit := 98304) (p := p) r
        ⟨ho, Nat.le_refl _, hpre.neError, hpre.stateInv⟩
    have hev'_d : Phase.eval s.p' (BitBuf.stream (Window.rest src s.c') s.r'.buf) = some d := by
      rw [← s.heval, hpre.evalEq]
    have hne : s.p' ≠ .error := fun hpe => by simp [hpe, Phase.eval_error] at hev'_d
    have herr_iff := stateInv_error_iff s.hs'
    have herr : (!s.r'.buf.ok || s.r'.blk.mode == modeError) = false := by
      by_cases h1 : s.r'.buf.ok = false
      · exact absurd (herr_iff.mpr (Or.inl h1)) hne
      · by_cases h2 : s.r'.blk.mode = modeError
        · exact absurd (herr_iff.mpr (Or.inr h2)) hne
        · cases hb : s.r'.buf.ok <;> simp_all
    have hdone_iff := stateInv_done_iff s.hs'
    have heq_len := stepOut_len_eq hne hpre.outEq s.hstep
    by_cases hdone : (s.r'.blk.mode == modeEnd) = true
    · have hm : s.r'.blk.mode = modeEnd := by simpa [beq_iff_eq] using hdone
      have hok : s.r'.buf.ok = true := by cases hb : s.r'.buf.ok <;> simp_all
      obtain ⟨hist', hp'⟩ := hdone_iff.mpr ⟨hok, hm⟩
      have hs' := s.hs'
      rw [hp'] at hs' hev'_d heq_len
      simp only [Phase.eval_done, Option.some.injEq] at hev'_d
      have hwin' : WindowMatches hist' s.out' s.r'.win := by
        cases hs' with
        | done hw _ hk _ _ hwm => exact hwm
      have heq_hist := hwin'.eq_hist (by simpa [Phase.hist] using heq_len)
      exact
        ⟨repackReader src s.c', s.r'.buf, by
          simp [runLoop, ho, s.hinf, herr, hdone, heq_hist, ← hev'_d], by simp [← hev'_d]⟩
    · have hnd' : ∀ h, s.p' ≠ .done h := fun h hp' => by
        obtain ⟨_, hm⟩ := hdone_iff.mp ⟨h, hp'⟩
        simp [hm] at hdone
      have hm' := s.hmeas hpre.neDone hne
      have hmeas0 := hpre.measLt
      have hm_rec :
        Phase.measure s.p' (BitBuf.stream (Window.rest src (repackReader src s.c')) s.r'.buf) <
          fuel := by
        simp only [repackReader_rest]
        omega
      obtain ⟨c', b', hrec⟩ :=
        ih (c := repackReader src s.c') (r := s.r') (out := s.out') (p := s.p')
          ⟨s.hs', hne, hnd', heq_len, hm_rec, by simpa [repackReader_rest] using hev'_d,
            hpre.outFits⟩
      exact ⟨c', b', by simp [runLoop, ho, s.hinf, herr, hdone, hrec.1], hrec.2⟩

/-- Fixed-window decoding soundness: whenever `run src` succeeds, `Spec.inflate` succeeds on
`Spec.bitsOf src.toList` with the exact same bytes and remaining bit stream. -/
theorem inflate_run_sound (src : Slice UInt8) {bytes : List UInt8} {c' : Window 0 src.len}
    {b' : BitBuf} (h : run src = some (bytes, c', b')) :
    Spec.inflate (Spec.bitsOf src.toList) =
      some ⟨bytes, BitBuf.stream (Window.rest src c') b'⟩ := by
  obtain ⟨u, z, hz⟩ := stateInv_start zeroWin
  have hbz : z.bits = ⟨0, 0, true⟩ := by
    have hpost :=
      Triple.post_of_eq_some (u, z) (start.spec initState) (start.pre_of_isSome initState) hz.1
    simp only [start.Post] at hpost
    simpa [initState] using hpost.2.1
  simp only [run, hz.1] at h
  have hs :=
    inflate_runLoop_sound (r := ⟨z.bits, z.block, z.codes, zeroWin⟩) (16 * src.toList.length + 2)
      ⟨hz.2, by simp, by simp [Phase.hist]⟩ h
  simpa [hbz, Phase.eval_header_eq, Spec.inflate] using hs

/-- Fixed-window decoding correctness: `run src` succeeds with `Spec.inflate`'s exact output and
remaining bit stream whenever the decompressed output fits in `98046` bytes (`98304 - 258`). -/
theorem inflate_run_correct (src : Slice UInt8) (d : Spec.Decoded)
    (hspec : Spec.inflate (Spec.bitsOf src.toList) = some d) (hfit : d.out.length + 258 ≤ 98304) :
    ∃ c' b', run src = some (d.out, c', b') ∧ BitBuf.stream (Window.rest src c') b' = d.rest := by
  obtain ⟨u, z, hz⟩ := stateInv_start zeroWin
  have hbz : z.bits = ⟨0, 0, true⟩ := by
    have hpost :=
      Triple.post_of_eq_some (u, z) (start.spec initState) (start.pre_of_isSome initState) hz.1
    simp only [start.Post] at hpost
    simpa [initState] using hpost.2.1
  have hmeas :
    Phase.measure (.header []) (BitBuf.stream (Window.rest src (sliceWindow src)) z.bits) <
      16 * src.toList.length + 2 := by
    rw [hbz, sliceWindow_rest, bitBuf_stream_init, Phase.measure, ← bytesBits_eq_bitsOf,
      BitBuf.length_bytesBits]
    omega
  have heval :
    Phase.eval (.header []) (BitBuf.stream (Window.rest src (sliceWindow src)) z.bits) =
      some d := by
    rw [hbz, sliceWindow_rest, bitBuf_stream_init, Phase.eval_header_eq]
    simpa [Spec.inflate] using hspec
  obtain ⟨c', b', hrec⟩ :=
    inflate_runLoop_complete (r := ⟨z.bits, z.block, z.codes, zeroWin⟩) (16 * src.toList.length + 2)
      ⟨hz.2, by simp, (fun _ h => by cases h), by simp [Phase.hist], hmeas, heval, hfit⟩
  exact ⟨c', b', by simp [run, hz.1, hrec.1], hrec.2⟩

/-! ## Sliding-window decoder -/

/-- Run up to `fuel` steps of `inflate`, sliding the `98304`-byte window back to `32768` bytes
whenever `out' + 258 > 98304` and collecting emitted bytes into `acc`. -/
noncomputable def runSlidingLoop (src : Slice UInt8) :
    Nat →
      Window 0 src.len →
      BitBuf →
      Block →
      Codes → Arr UInt8 98304 → Nat → List UInt8 → Option (List UInt8 × Window 0 src.len × BitBuf)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, c, b, blk, k, win, out, acc =>
    if _h : out + 258 ≤ 98304 then
      match inflate src c b blk k win out 98304 with
      | none => none
      | some (out', c', b', blk', k', win') =>
        let cNext := repackReader src c'
        if !b'.ok || blk'.mode == modeError then none
        else
          let acc' := acc ++ (win'.toList.take out').drop out
          if blk'.mode == modeEnd then some (acc', cNext, b')
          else
            if 98304 < out' + 258 then
              runSlidingLoop src fuel cNext b' blk' k' (slideWin win' out') 32768 acc'
            else runSlidingLoop src fuel cNext b' blk' k' win' out' acc'
    else none

/-- Decode an entire DEFLATE stream from `src`, sliding the window whenever needed. -/
noncomputable def runSliding (src : Slice UInt8) :
    Option (List UInt8 × Window 0 src.len × BitBuf) :=
  match start initState with
  | none => none
  | some (_, z) =>
    runSlidingLoop src (16 * src.toList.length + 2) (sliceWindow src) z.bits z.block z.codes zeroWin
      0 []

/-- Hypotheses for `inflate_runSlidingLoop_correct`. This is proof-only evidence. -/
private structure RunSlidingPre (src : Slice UInt8) (fuel : Nat) (c : Window 0 src.len)
    (r : DecodeRegs) (out : Nat) (p : Phase) : Prop where
  /-- state invariant holds -/
  stateInv : StateInv r.buf r.blk r.codes r.win out p
  /-- abstract phase is not `.error` -/
  neError : p ≠ .error
  /-- abstract phase is not `.done` -/
  neDone : ∀ h, p ≠ .done h
  /-- output cursor has 258-byte headroom below 98304 -/
  outRoom : out + 258 ≤ 98304
  /-- phase measure fits below `fuel` -/
  measLt : Phase.measure p (BitBuf.stream (Window.rest src c) r.buf) < fuel

private theorem inflate_runSlidingLoop_correct {src c r out p} (fuel : Nat)
    (hpre : RunSlidingPre src fuel c r out p) :
    (runSlidingLoop src fuel c r.buf r.blk r.codes r.win out p.hist).map
        (fun r => (⟨r.1, BitBuf.stream (Window.rest src r.2.1) r.2.2⟩ : Spec.Decoded)) =
      Phase.eval p (BitBuf.stream (Window.rest src c) r.buf) := by
  induction fuel generalizing c r out p with
  | zero =>
    have := hpre.measLt
    omega
  | succ fuel ih =>
    have ho := hpre.outRoom
    obtain ⟨s⟩ :=
      inflate_step_correct (src := src) (c := c) (out := out) (limit := 98304) (p := p) r
        ⟨ho, Nat.le_refl _, hpre.neError, hpre.stateInv⟩
    simp only [runSlidingLoop, ho, reduceDIte, s.hinf]
    by_cases herr : (!s.r'.buf.ok || s.r'.blk.mode == modeError) = true
    · have hpe : s.p' = .error := by
        rcases Bool.or_eq_true_iff.mp herr with hb | hm
        · exact (stateInv_error_iff s.hs').mpr (Or.inl (Bool.eq_false_iff.mpr (by simp_all)))
        · exact (stateInv_error_iff s.hs').mpr (Or.inr (by simpa [beq_iff_eq] using hm))
      simp [herr, s.heval, hpe, Phase.eval_error]
    · have hne := step_not_error s.hs' herr
      simp only [herr, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, hadd⟩ := stepOut_added s.hs' hne s.hstep
      have hm' := s.hmeas hpre.neDone hne
      by_cases hdone : (s.r'.blk.mode == modeEnd) = true
      · have hm : s.r'.blk.mode = modeEnd := by simpa [beq_iff_eq] using hdone
        have hok : s.r'.buf.ok = true := by cases hb : s.r'.buf.ok <;> simp_all
        obtain ⟨hist', hp'⟩ := (stateInv_done_iff s.hs').mpr ⟨hok, hm⟩
        have hhist_eq : p.hist ++ (s.r'.win.toList.take s.out').drop out = hist' := by
          rw [← hadd, hp', Phase.hist]
        simp [hdone, hhist_eq, s.heval, hp', Phase.eval_done]
      · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
        have hnd' : ∀ h, s.p' ≠ .done h := fun h hp' => by
          obtain ⟨_, hm⟩ := (stateInv_done_iff s.hs').mp ⟨h, hp'⟩
          simp [hm] at hdone
        have hmeas0 := hpre.measLt
        have hm_rec :
          Phase.measure s.p' (BitBuf.stream (Window.rest src (repackReader src s.c')) s.r'.buf) <
            fuel := by
          simp only [repackReader_rest]
          omega
        by_cases hfull : 98304 < s.out' + 258
        · have ho32 : 32768 ≤ s.out' := by omega
          have hs_slide :
            StateInv s.r'.buf s.r'.blk s.r'.codes (slideWin s.r'.win s.out') 32768 s.p' :=
            s.hs'.slide ho32 fun i hi => slideWin_get ho32 s.hout' hi
          have ih' :=
            ih (c := repackReader src s.c') (r :=
              ⟨s.r'.buf, s.r'.blk, s.r'.codes, slideWin s.r'.win s.out'⟩) (out := 32768) (p := s.p')
              ⟨hs_slide, hne, hnd', by omega, hm_rec⟩
          simp only [hfull, ↓reduceIte, ← hadd]
          simpa [s.heval, repackReader_rest] using ih'
        · have ih' :=
            ih (c := repackReader src s.c') (r := s.r') (out := s.out') (p := s.p')
              ⟨s.hs', hne, hnd', by omega, hm_rec⟩
          simp only [hfull, ↓reduceIte, ← hadd]
          simpa [s.heval, repackReader_rest] using ih'

/-- Full end-to-end correctness of the DEFLATE decoder. On every input byte slice `src`,
`runSliding src` succeeds if and only if `Spec.inflate (Spec.bitsOf src.toList)` succeeds, and
when both succeed, their decompressed bytes and remaining bit streams are equal. -/
theorem inflate_runSliding_correct (src : Slice UInt8) :
    (runSliding src).map
        (fun r => (⟨r.1, BitBuf.stream (Window.rest src r.2.1) r.2.2⟩ : Spec.Decoded)) =
      Spec.inflate (Spec.bitsOf src.toList) := by
  obtain ⟨u, z, hz⟩ := stateInv_start zeroWin
  have hbz : z.bits = ⟨0, 0, true⟩ := by
    have hpost :=
      Triple.post_of_eq_some (u, z) (start.spec initState) (start.pre_of_isSome initState) hz.1
    simp only [start.Post] at hpost
    simpa [initState] using hpost.2.1
  have hmeas :
    Phase.measure (.header []) (BitBuf.stream (Window.rest src (sliceWindow src)) z.bits) <
      16 * src.toList.length + 2 := by
    rw [hbz, sliceWindow_rest, bitBuf_stream_init, Phase.measure, ← bytesBits_eq_bitsOf,
      BitBuf.length_bytesBits]
    omega
  have hcor :=
    inflate_runSlidingLoop_correct (r := ⟨z.bits, z.block, z.codes, zeroWin⟩)
      (16 * src.toList.length + 2) ⟨hz.2, by simp, (fun _ h => by cases h), by omega, hmeas⟩
  rw [hbz, sliceWindow_rest, bitBuf_stream_init, Phase.eval_header_eq] at hcor
  simpa [runSliding, hz.1, hbz, Phase.hist, Spec.inflate] using hcor

/-- Equivalence form of `inflate_runSliding_correct` for successful decoding. -/
theorem inflate_runSliding_some_iff (src : Slice UInt8) (d : Spec.Decoded) :
    (∃ c' b',
        runSliding src = some (d.out, c', b') ∧ BitBuf.stream (Window.rest src c') b' = d.rest) ↔
      Spec.inflate (Spec.bitsOf src.toList) = some d := by
  rw [← inflate_runSliding_correct]
  cases h : runSliding src with
  | none => simp
  | some r =>
    rcases r with ⟨bytes, c', b'⟩
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro ⟨c'', b'', hs, hrest⟩
      cases hs
      cases d
      simpa using hrest
    · intro heq
      cases heq
      exact ⟨c', b', rfl, rfl⟩

/-- Equivalence form of `inflate_runSliding_correct` for rejected inputs. -/
theorem inflate_runSliding_none_iff (src : Slice UInt8) :
    runSliding src = none ↔ Spec.inflate (Spec.bitsOf src.toList) = none := by
  rw [← inflate_runSliding_correct, Option.map_eq_none_iff]

end Millipede.Examples.Deflate
