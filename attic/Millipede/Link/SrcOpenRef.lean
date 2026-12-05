module

public import Millipede.Link.SrcOpen
public import Millipede.Link.SrcOpenLower
public import Millipede.Compile.LowerRefEntry
public import Millipede.Link.SrcHoistRef

@[expose] public section

/-!
# One call of a reference export in the open semantics

A reference function takes some parameters by reference and hands back its `&mut` parameters'
final values in place. A C caller enters such an export with no Flat `call` pushing its block, so
the root block of the start is the function's own block, and the blocks the caller lends hold the
referents and the result range. The lowering's simulation of the function from that block,
with the exit stores that zero the padding it leaves in its caller's memory
(`Flat.padExit`), in the open run setting of the module's imports is an open Flat run that,
while the live blocks stay apart, makes each access in a live block, meets each import's
precondition, and ends with the Core result: the declared result in words or at the result
pointer, each `&mut` referent holding its final value, and every other byte of the lent blocks
unchanged.

Theorem map:
- `refAddedEntry`: the code of an added reference function, `refAddedCode`, with the exit stores
  (`Flat.padExit`) or without them (`Flat.lowerRefEntry`), ends with the Core result.
- `openEndsAtRef_of`: the open Flat run of that code from its root block with lent blocks ends
  (`OpenEndsAt`) with the Core result (`RefEnd`), by `refAddedEntry` and `ReachLG.onextN`.
- `exportRunRef`: the open Lin call of a reference export in a module's view ends, meets its
  imports' preconditions and holds the Core result (`RefEnd`) within the Core steps, when the
  linearized program that the view renumbers into holds the export's code `refAddedCode`
  (`OpenProgFacts`), by `openEndsAtRef_of`, `OpenRenum.apart`, `OpenEndsAt.oreturns`,
  `OpenEndsAt.sepH` and the renumbering's `OpenRenum.oreturns` and `OpenRenum.callsMeet`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- What the end state `s` of a run of the reference function `d` holds of its Core result `r`,
when the run started from frame `G`, the root block and memory of `start` and the lent blocks
`lent`, with extents `ext` (proof-only evidence). The state's world is the result's, and from a
running world the declared result is in the scratch slots from `RX` or at the result pointer, each
`&mut` referent holds its parameter's final value, and every byte of the lent blocks outside the
root block and the writable lent ranges keeps its value. -/
structure RefEnd (d : RefDef) (start : Millipede.Start) (lent : List Block) (ext : Nat → Option Nat)
    (G : Frame) (r : Out (Ty.pair d.ret (.tup d.outs)).carrier) (s : Flat.State) : Prop where
  /-- the end's world is the Core result's -/
  world : s.world = r.world
  /-- a word result is in the scratch slots from `RX` -/
  words : r.world.halted = false → refWordRet d.ret = true → WordsRel d.ret r.val.1 s.frame RX
  /-- a result through the result pointer is at the pointer, which is also in `RA` -/
  ptr : r.world.halted = false → resPtr d.ret = true →
    s.frame RA = G FR ∧ Data.reprBytes r.val.1 (rd s.mem (G FR).toNat d.ret.size)
  /-- each `&mut` referent holds its parameter's final value -/
  outs : r.world.halted = false → d.modes.OutsAt (d.argFrame G) s.mem ext 0 r.val.2
  /-- every byte of the lent blocks outside the root block and the writable ranges is kept -/
  keeps : r.world.halted = false → ∀ a, InLive (Blocks.lending start lent) a →
    ¬ InR start.root.base.toNat start.root.size a →
    (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) →
    s.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)

/-- The code of an added function with reference view `d`, with or without the exit stores, run
from the root block of a start with lent blocks, ends with the declared result, each `&mut` referent
holding its final value and every other byte of the lent blocks kept. Without the stores this is
`Flat.lowerRefEntry`, and with them `Flat.padExit`, which asks that the stores can run
(`PadExitOk`). -/
theorem refAddedEntry {run : RunSetting} {d : RefDef} {start : Millipede.Start} {lent : List Block}
    {ext : Nat → Option Nat} {env : Env d.params} {G : Frame} {w : World} {exits : Bool}
    (R : RefRootEntry run d start lent ext env G w) (hpad : exits = true → PadExitOk d ext)
    (k : List Kont) (c : Nat) :
    let out := d.body.exec run.oracle .nil run.costModel .nil (Hb.of !d.outs.isEmpty) env w
    ReachLG run ⟨refAddedCode d exits, k, G, start.heap, w, c, Blocks.lending start lent⟩ fun s' =>
      s'.world = out.world ∧ s'.clock ≤ c + out.steps ∧
      (out.world.halted = true ∨
        (s'.cur = .skip ∧ s'.kont = k ∧
          (refWordRet d.ret = true → WordsRel d.ret out.val.1 s'.frame RX) ∧
          (resPtr d.ret = true → s'.frame RA = G FR ∧
            Data.reprBytes out.val.1 (rd s'.mem (G FR).toNat d.ret.size)) ∧
          d.modes.OutsAt (d.argFrame G) s'.mem ext 0 out.val.2 ∧
          (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
            (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) →
            s'.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
          s'.blocks.lent = lent)) := by
  intro out
  cases exits
  · exact (Flat.lowerRefEntry run d start lent ext env G w k c R).mono fun s' ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, h3.imp_right fun ⟨a, b, e, f, g, i, j, _⟩ => ⟨a, b, e, f, g, i, j⟩⟩
  · exact (Flat.padExit run d start lent ext env G w k c R (hpad rfl)).mono fun s' ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, h3.imp_right fun ⟨a, b, e, f, g, _, i, j⟩ => ⟨a, b, e, fun hr => (f hr).imp_right And.left, g, i, j⟩⟩

/-- The open Flat run of a reference export's code from its own block, the root block of `start`,
with the blocks `lent` that its caller lends, ends with every access in a live block and every call
of an import meeting its precondition (`OpenEndsAt`), and its end, within the Core body's steps,
holds the body's Core result (`RefEnd`), as long as the live blocks stay apart. The proof reads the
simulation `Flat.lowerRefEntry` as an open Flat run (`ReachLG.onextN`). -/
theorem openEndsAtRef_of {d : RefDef} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    {start : Millipede.Start} {lent : List Block} {ext : Nat → Option Nat} {env : Env d.params}
    {G : Frame} {w : World} {exits : Bool}
    (R : RefRootEntry (openRun Millipede.X64.costModel oracle imps) d start lent ext env G w)
    (hpad : exits = true → PadExitOk d ext)
    (ops : List Operand) (dst : Nat) (saved : Frame) :
    ∃ n, OpenEndsAt Millipede.X64.costModel imps oracle
        (Lin.callState (refAddedCode d exits) ops dst saved G start.heap w (Blocks.lending start lent))
        ops dst saved n ∧
      (Flat.SepH (openRun Millipede.X64.costModel oracle imps) (Imp.hooks oracle imps) n
          (Lin.callState (refAddedCode d exits) ops dst saved G start.heap w (Blocks.lending start lent)) →
        let s := onextN Millipede.X64.costModel imps oracle n
          (Lin.callState (refAddedCode d exits) ops dst saved G start.heap w (Blocks.lending start lent))
        let r := d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w
        s.clock ≤ r.steps ∧ RefEnd d start lent ext G r s) := by
  have hsim := refAddedEntry R hpad [.ret ops dst saved] 0
  obtain ⟨n, hm, he⟩ := ReachLG.onextN hsim
  simp only [Lin.callState]
  refine ⟨n, ⟨fun m hlt hs => (hm m hlt hs).1, fun m im args d' hlt hs hw hc => (hm m hlt hs).2 hw im args d' hc,
    fun hs => ?_⟩, fun hs => ?_⟩ <;> obtain ⟨s', he', hcl, hw', hcl', hend⟩ := he hs <;>
    have hsw := congrArg Flat.State.world he' <;> have hsc := congrArg Flat.State.cur he' <;>
    have hsk := congrArg Flat.State.kont he' <;> have hsf := congrArg Flat.State.frame he' <;>
    have hsm := congrArg Flat.State.mem he' <;>
    simp only [Flat.eraseClock] at hsw hsc hsk hsf hsm
  · -- the end is halted or back at the pending return
    rcases hend with hh | ⟨h1, h2, -⟩
    · exact Or.inl (by rw [hsw, hw']; exact hh)
    · exact Or.inr ⟨by rw [hsc, h1], by rw [hsk, h2]⟩
  · -- the clock, the world, and from a running world the simulation's end facts
    have hrun : ∀ hr : (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w).world.halted = false,
        _ := fun hr => hend.resolve_left (by simpa [openRun] using (Bool.eq_false_iff.1 hr))
    refine ⟨Nat.le_trans hcl (by simpa [openRun] using hcl'), ⟨hsw.trans hw', fun hr hq => ?_,
      fun hr hq => ?_, fun hr => ?_, fun hr a ha hroot hmut => ?_⟩⟩ <;>
      obtain ⟨-, -, hW, hP, hO, hK, -⟩ := hrun hr
    · rw [hsf]; exact hW hq
    · rw [hsf, hsm]; exact hP hq
    · rw [hsm]; exact hO
    · rw [hsm]; exact hK a ha hroot hmut

/-- The open Lin call of a reference export `d` in a module's view `V` ends and meets its imports'
preconditions from an entry with frame `G`, the root block and memory of `start` and the lent
blocks `lent`, when the call keeps its blocks apart (`OApartWhile`). Its outcome comes from an open
Flat state within the Core body's steps that holds the Core result (`RefEnd`). The view renumbers
into a linearized program `Q` that holds the export's code `refAddedCode d exits` (`OpenProgFacts`), whose
calls of imports match the callee map `imps` of the open run, and every import's stack holds its
function's data block. The open Flat run of the code ends (`openEndsAtRef_of`), and the guard,
carried from the view to `Q` (`OpenRenum.apart`), lifts the run to the open Lin call in `Q`
(`OpenEndsAt.oreturns`), which the renumbering carries back to the view. -/
theorem exportRunRef {V Q : Lin.Prog} {I J : ImpMap} {renumbering : Nat → Nat} {keep : Nat → Bool}
    {g : Nat} {d : RefDef} {exits : Bool} {ops : List Operand} {frame dataSize : Nat}
    (F : OpenProgFacts V Q I J renumbering keep g (refAddedCode d exits) ops frame dataSize)
    {imps : Flat.Callee → Option Imp} (hM : Lin.ImpsMatch Q imps J)
    (hdata : ∀ g im gf, J g = some im → Q.funs[g]? = some gf → gf.data ≤ im.stack)
    {oracle : Oracle} {start : Millipede.Start} {lent : List Block} {ext : Nat → Option Nat}
    {env : Env d.params} {G : Frame} {w : World}
    (R : RefRootEntry (openRun Millipede.X64.costModel oracle imps) d start lent ext env G w)
    (hpad : exits = true → PadExitOk d ext)
    (hA : OApartWhile Millipede.X64.costModel V I oracle
      (linEntry g G start.heap w (Blocks.lending start lent))) :
    ∃ s : Flat.State,
      OReturns Millipede.X64.costModel V I oracle g G start.heap w (Blocks.lending start lent)
        ⟨ops.map (·.eval s.frame), s.mem, s.world⟩ s.clock ∧
      CallsMeet Millipede.X64.costModel V I oracle
        (linEntry g G start.heap w (Blocks.lending start lent)) ∧
      s.clock ≤ (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w).steps ∧
      RefEnd d start lent ext G
        (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w) s := by
  obtain ⟨lfn, E, hret⟩ := F.entry
  obtain ⟨jf, jpc, hJ⟩ := F.selfJump
  -- the open Flat run of the code ends with the Core result
  obtain ⟨n, hrun, hpost⟩ := openEndsAtRef_of R hpad ops 0 (fun _ => 0)
  rw [← hret] at hrun hpost
  -- the guard in `Q`, which removes the guard of the Flat run
  have hk0 : Lin.Kept keep (linEntry g G start.heap w (Blocks.lending start lent)) :=
    ⟨F.kept, by simp [linEntry]⟩
  have hA' := F.renum.apart hk0 hA
  obtain ⟨hO, hC⟩ := OpenEndsAt.oreturns hM E hJ hrun hdata hA'
  obtain ⟨hclk, hend⟩ := hpost (OpenEndsAt.sepH hM E hJ hrun hdata hA')
  refine ⟨_, ?_, F.renum.callsMeet hk0 hC, hclk, hend⟩
  rw [← hret]
  exact F.renum.oreturns F.kept hO

end Millipede.Comp.X64
