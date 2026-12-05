module

public import Millipede.Link.BuildISim.MemberRun
public import Millipede.Link.BuildISim.MemberRunImps

@[expose] public section

/-!
# The hooks of a member's calls by signature

The open Flat run of a member's body calls each import by signature through the hook of the
machine import of the callee's name. When the machine imports meet the imports' interfaces
(`ImpsIface`), that hook realizes the import's meaning within its declared charge.

## Theorem map

- `ImpsIface.get`: the machine imports meet each interface of the list at its meaning, read at a
  member of the interfaces' signatures, by induction over the list.
- `Part.importSigHook`: in a built part, the hook of a call by signature of an import without `&mut`
  parameters realizes the import's meaning within its declared charge (`SigHookSound`), from
  `Part.calleeImps_hook`, `ImpsIface.get` and `ImpIface.sigHook`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- When machine imports meet a list of interfaces (`ImpsIface`), each member of the interfaces'
signatures is the signature of an interface of the list at the member's position, and a machine
import of that interface's name meets it at the member's meaning. -/
theorem ImpsIface.get {k : Nat} {imps : List Export} :
    ∀ {xs : List IfaceConv} {sems : Oracle → FEnv (IfaceConv.sigs xs)},
      ImpsIface k imps xs sems → ∀ {s : FSig} (mem : FMem s (IfaceConv.sigs xs)),
      ∃ x, xs[mem.idx]? = some x ∧ ∃ hs : x.decl.fsig = s, ∃ e ∈ imps, e.name = x.decl.name ∧
        ImpIface k x (fun oracle => cast (by subst hs; rfl) ((sems oracle).get mem))
          x.decl.callCost x.decl.stackCeil (e.imp k)
  | [], _, _, _, mem => nomatch mem
  | x :: xs, sems, h, _, mem => by
    change FMem _ (x.decl.fsig :: IfaceConv.sigs xs) at mem
    cases mem with
    | here =>
      obtain ⟨e, he, hn, hI⟩ := h.1
      refine ⟨x, rfl, rfl, e, he, hn, ?_⟩
      have hsem : (fun oracle => cast rfl ((sems oracle).get FMem.here)) =
          (fun oracle => match sems oracle with | .cons f _ => f) := by
        funext oracle; generalize sems oracle = S; cases S; rfl
      rw [hsem]; exact hI
    | there mem =>
      obtain ⟨x', hx', hs, e, he, hn, hI⟩ := ImpsIface.get h.2 mem
      refine ⟨x', by simpa [FMem.idx] using hx', hs, e, he, hn, ?_⟩
      have hsem : (fun oracle => cast (by subst hs; rfl) ((sems oracle).get (FMem.there mem))) =
          (fun oracle => cast (by subst hs; rfl)
            ((match sems oracle with | .cons _ fs => fs : FEnv (IfaceConv.sigs xs)).get mem)) := by
        funext oracle; generalize sems oracle = S; cases S; rfl
      rw [hsem]; exact hI

/-- In a built part of module `m`, a call by signature of import `mem` without `&mut` parameters,
whose interface `IfaceConv.ofValue d` passes at most six argument words of the kinds its types give
and returns a result, is hooked in the open run of the imports `Part.calleeImps` with a hook that
realizes the import's meaning within its declared charge (`SigHookSound`).

The hook is that of the machine import of the callee's name called by signature
(`Part.calleeImps_hook`), which meets the interface (`ImpsIface.get`), so `ImpIface.sigHook`
applies. -/
theorem Part.importSigHook {o : Compile.Options} {m : ModSrcI} {out : Mod.Out} {P : Part}
    (B : PartBuilt o m out P) {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    {imps : List Export} (hI : ImpsAt m P calleeSems imps) {d : IfaceDecl}
    (mem : FMem d.fsig (IfaceConv.sigs m.imports)) (hx : m.imports[mem.idx]? = some (IfaceConv.ofValue d))
    (hconv : d.conv.kinds = (SigConv.ofTypes d.fsig.params d.fsig.ret).kinds) (hfits : d.conv.Fits d.fsig.params d.fsig.ret)
    (hret : d.conv.ret ≠ .none)
    (hsix : (if d.conv.retPtr then 1 else 0) + d.fsig.params.length ≤ 6) (oracle : Oracle) :
    ∃ hk, (openRun Millipede.X64.costModel oracle (P.calleeImps m imps)).callHook
        (importCallee ⟨d.name, d.conv⟩ d.fsig.params d.fsig.ret) = some hk ∧
      SigHookSound d.conv d.fsig.req ((calleeSems oracle).get mem) d.callCost hk := by
  -- the machine import that hooks the callee's name is the one that meets the interface
  obtain ⟨e, -, hen, huniq, hhook⟩ := Part.calleeImps_hook B hI hx
  obtain ⟨x, hx', hs, e', he', hn', hIf⟩ := ImpsIface.get hI.iface mem
  rw [hx] at hx'; cases hx'
  cases huniq e' he' hn'
  refine ⟨_, hhook _ oracle rfl, ?_⟩
  exact ImpIface.sigHook hIf hconv hfits hret hsix oracle

end Millipede.Comp.X64
