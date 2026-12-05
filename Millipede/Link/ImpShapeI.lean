module

public import Millipede.Link.ModuleOf

@[expose] public section

/-!
# The machine shape of an import that may take references

A module compiled by interface calls each import at the signature it recorded for the import's name,
so a machine function can stand for that import when its contract has the shape that the recorded
signature describes (`ImpShapeI`). The shape is the one an export of a compiled module has: it lends
the callee exactly the writable and read-only ranges that the signature's convention reads off the
argument words, so an import that takes a reference owns the bytes its caller lends it and an import
that takes only words owns none. `ImpsShaped` asks this of every machine import of a compiled part,
and `ModuleSimI` takes it as a premise, which a link discharges from the exporters' parts.
-/

namespace Millipede.Comp.X64

/-- Machine function `e` can stand for an import that the compiled module recorded with signature
`sg`, with frames starting at slot `k` and `c` caller-saved register locations (proof-only evidence).
Its name and returned words are the signature's, and the ranges its contract owns and shares are the
lent and shared ranges of the signature's convention. Its contract reads only the bytes lent to it,
leaves every byte it does not own as it was and returns the signature's number of words. Each argument word
it reads is live at its entry in the signature, because a caller moves only those words into their
registers, and that includes every word a lent range depends on. Its stack
covers the signature's frame and stays within the stack the signature records, and the signature's
frame, returned words, entry live set and entry potential fit x64 and the caller's budget. -/
structure ImpShapeI (k c : Nat) (sg : Mod.Sig) (e : Export) : Prop where
  /-- the function carries the signature's name -/
  name : e.name = sg.name
  /-- the function returns the signature's number of words -/
  rets : e.sig.rets = sg.rets
  /-- the ranges the function may write are the convention's lent ranges -/
  data : ∀ args, e.sig.data args = sg.conv.lent args
  /-- the ranges the function only reads are the convention's shared ranges -/
  shared : ∀ args, e.sig.shared args = sg.conv.shared args
  /-- the contract fits the argument and result registers -/
  fits : e.sig.Fits
  /-- the meaning reads only the bytes lent to the function -/
  onLent : e.OnLent
  /-- the precondition reads only the bytes lent to the function -/
  preOnLent : e.PreOnLent
  /-- the meaning leaves every byte the function does not own as it was -/
  keeps : e.Keeps
  /-- from an entry that meets the precondition the function returns its number of words -/
  retsLen : e.RetsLen
  /-- each argument word the function reads is live at the signature's entry -/
  reads : ∀ j, j < e.sig.args → e.sig.reads j = true → k + Compile.x64Args.getD j 0 ∈ sg.live
  /-- the function's stack covers the frame of the signature -/
  stack : (Millipede.X64.frameModel.words k c).frame sg.frame ≤ e.sig.stack
  /-- the function's stack is within the stack the signature records -/
  stackLe : e.sig.stack ≤ sg.stack
  /-- the signature's frame and returned words fit x64's limits -/
  fit : sg.frame < 2 ^ 24 ∧ sg.rets ≤ 2
  /-- the signature's entry live set lies in the caller-saved locations -/
  entryLive : ∀ x ∈ sg.live, k ≤ x ∧ x < k + c
  /-- each location live at the signature's entry is the location of a pair of its entry map -/
  liveMapped : ∀ x ∈ sg.live, ∃ p ∈ sg.entry, p.2 = x
  /-- the instructions beyond the callee's clock are within the function's bound -/
  overLe : ∀ oracle vs h w, e.over ≤ e.sig.cost oracle vs h w
  /-- the signature's entry potential pays for the returned words' moves and the part of the bound
  beyond the callee's clock -/
  pot : ∀ v, sg.pot = some v →
    (Sel.CallOps.resFuel sg.rets : Int) + e.over ≤ Millipede.X64.fpEntry.length + 1 + min k sg.frame + v + sg.rets

/-- A function that has the shape of the signature `sg` its module exports has the shape of every
signature that agrees with `sg`, which equals `sg` but for a stack at least `sg`'s. -/
theorem ImpShapeI.ofAgree {k c : Nat} {sg sg' : Mod.Sig} {e : Export} (h : ImpShapeI k c sg e)
    (ha : sg.Agree sg') : ImpShapeI k c sg' e := by
  obtain ⟨heq, hle⟩ := ha
  rw [← heq]
  exact { h with stackLe := Nat.le_trans h.stackLe hle }

/-- Each machine import among `imps` of the compiled part `P` can stand for every signature of its
name that `P` was compiled against (proof-only). -/
def ImpsShaped (P : Part) (imps : List Export) : Prop :=
  ∀ e ∈ imps, ∀ sg ∈ P.out.imports, sg.name = e.name → ImpShapeI P.k (Compile.x64C P.o) sg e

end Millipede.Comp.X64
