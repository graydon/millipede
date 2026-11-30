module

public import Millipede.Format.Serve
public import Millipede.Compile.LowerExt

@[expose] public section

/-!
# Servers over formats: the shared code

The code that every server of `Millipede/Format/Serve.lean` shares: the system calls it makes, and
`fill`, which reads more input into the buffer of 256 bytes. The contract of `fill` is one read of
the protocol, the call `Serve.readCall` and what its reply does to the buffer (`ReadStepA`), and
`ReadStepA.view` turns it into the step of a server's view.
-/

namespace Millipede.Format.Serve

open Millipede Std.WP

set_option experimental.vcgen true

mp extern "read" srvRead (fd : UInt64) (buf : &mut [U8]) : UInt64
mp extern "write" srvWrite (fd : UInt64) (buf : &[U8]) : UInt64
mp extern noreturn "exit" srvExit (code : UInt64) : UInt64

/-- What a read whose reply is `a` does to the input buffer `inb` holding `len` bytes and the
end-of-input flag `eof`: the bytes delivered land at `len`; a count of 0, or one above the room
left, ends the input with the length unchanged; otherwise the length grows by the count, and the
input ends when the buffer is full. -/
def ReadStepA (a : Reply) (inb : Arr UInt8 256) (len eof : UInt64) (inb' : Arr UInt8 256)
    (len' eof' : UInt64) : Prop :=
  inb'.toList = Flat.splice inb.toList len.toNat ((fitOut [256 - len.toNat] a.bytesOut).head?.getD []) ∧
  ((a.result.toNat = 0 ∨ 256 - len.toNat < a.result.toNat) → len' = len ∧ eof' = 1) ∧
  (¬ (a.result.toNat = 0 ∨ 256 - len.toNat < a.result.toNat) →
    len'.toNat = len.toNat + a.result.toNat ∧
      eof' = if len.toNat + a.result.toNat = 256 then 1 else eof)

/-- The buffer after a read at `len`: the bytes delivered land at `len`. -/
theorem ReadStepA.of_vwrite {a : Reply} {inb : Arr UInt8 256} {len eof len' eof' : UInt64}
    (hl : len.toNat ≤ 256)
    (h1 : (a.result.toNat = 0 ∨ 256 - len.toNat < a.result.toNat) → len' = len ∧ eof' = 1)
    (h2 : ¬ (a.result.toNat = 0 ∨ 256 - len.toNat < a.result.toNat) →
      len'.toNat = len.toNat + a.result.toNat ∧
        eof' = if len.toNat + a.result.toNat = 256 then 1 else eof) :
    ReadStepA a inb len eof
      (vwrite inb len.toNat ((fitOut [256 - len.toNat] a.bytesOut).head?.getD [])) len' eof' := by
  have := fitOut_one_le (256 - len.toNat) a.bytesOut
  rw [List.headD_eq_head?_getD] at this
  exact ⟨Flat.vwrite_toList inb len.toNat ((fitOut [256 - len.toNat] a.bytesOut).head?.getD [])
    (by omega), h1, h2⟩

/-- The call the code makes is `Serve.readCall`. -/
theorem readCall_eq {len : UInt64} (h : len.toNat ≤ 256) :
    (⟨"read", [0], [], [(256 - len).toNat]⟩ : Call) = readCall len.toNat := by
  have hle : len ≤ 256 := UInt64.le_iff_toNat_le.mpr (by simpa using h)
  simp [readCall, UInt64.toNat_sub_of_le _ _ hle]

set_option mp.autoSpec false in
/-- Read more input, until the end of the input or a full buffer. The contract is one read of the
protocol: the call `Serve.readCall` and what its reply does (`ReadStepA`). -/
mp def fill (inb : &mut Arr UInt8 256) (inLen : &mut UInt64) (eof : &mut UInt64)
    requires inLen.toNat ≤ 256
    ensures events = [(readCall inLen.toNat).event (oracle.answer history (readCall inLen.toNat))] ∧
      exited = false ∧ inLen.toNat ≤ inLen'.toNat ∧ inLen'.toNat ≤ 256 ∧
      ReadStepA (oracle.answer history (readCall inLen.toNat)) inb inLen eof inb' inLen' eof' :
      Unit := do
  let n := inLen
  let k := srvRead 0 (&mut inb[n.toUsize...<256])
  let stop := k == 0 || k > 256 - n
  let m := if stop then n else n + k
  inLen := m
  eof := if stop || m == 256 then 1 else eof

mp prove fill.spec := by
  intro oracle inb inLen eof; mp_history; rename_i hl
  have hle : inLen ≤ 256 := UInt64.le_iff_toNat_le.mpr (by simpa using hl)
  vcgen [fill]
  all_goals subst_vars
  all_goals simp only [World.ask_mk_live, readCall_eq hl] at *
  all_goals simp only [headD_match, UInt64.toNat_sub_of_le _ _ hle, UInt64.reduceToNat] at *
  all_goals generalize oracle.answer history (readCall inLen.toNat) = a at *
  all_goals exact ⟨_, rfl, rfl, trivial, by grind, by grind, ReadStepA.of_vwrite hl (by grind) (by grind)⟩

/-- A read in the reading phase, as the step of a view: the buffer, the length and the end flag
change as `ReadStepA` says, and the position and the state are kept. -/
theorem ReadStepA.view {St : Type} {a : Reply} {inb inb' : Arr UInt8 256} {len eof len' eof' : UInt64}
    {p p' : Nat} {s s' : St} (h : ReadStepA a inb len eof inb' len' eof') (heof : eof = 0) :
    ReadStep a ⟨inb.toList, len.toNat, p, decide (eof ≠ 0), s⟩
      ⟨inb'.toList, len'.toNat, p', decide (eof' ≠ 0), s'⟩ := by
  obtain ⟨hb, h1, h2⟩ := h
  subst heof
  refine ⟨by simpa using hb, fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨rfl, rfl⟩ := h1 hs; simp
  · obtain ⟨hl, rfl⟩ := h2 hs
    refine ⟨hl, ?_⟩
    simp only
    split <;> simp_all

end Millipede.Format.Serve
