module

public import Millipede.Link.BuildLIFacts
public import Millipede.Link.StackI

@[expose] public section

/-!
# The stack facts of the build that lowers by signature

`BuildIStackFacts` (Link/StackI) is what the stack bounds of a compiled module read of its build:
the number of the function that a call of each member reaches, that each import member reaches the
import of its interface's name, that the imports have distinct names, and that each own member's
function and the entry function have open bounds before the passes within their Core counts. This
file gives the first three for every successful `Mod.build`, and the counts from
`BuildLStack.Statement`, which states them for a module whose calls by body name no member and no
import (`ModSrcI.ByBodyFresh`).

The condition is needed. A call by body hoists a callee under its own name, and the linker binds a
call by signature of a member to the function of the member's symbol. When a member's body calls by
body a function of another member's symbol, the calls of that member may reach the callee of the
call by body, whose stack is not the member's.

## Theorem map

- `FLib.liftImp_idx`, `FLib.name?_liftImp` and `IfaceConv.getElem?_at` place an import member after
  the own members, at its index among the imports, which `ModSrcI.stackIdx_liftImp` reads.
- `Mod.build_buildIStackFacts` is the headline: with `BuildLStack.Statement`, every successful
  build gives `BuildIStackFacts` of the module its front compiled, at the part and the facts of
  `Mod.buildIFacts_of_front`.
-/

namespace Millipede

open Flat

/-! ## Import members -/

/-- An import of a library, as a member, comes after the library's own members, at its index among
the imports. -/
theorem FLib.liftImp_idx {importSigs : List FSig} :
    ∀ {fnSigs : List FSig} (L : FLib importSigs fnSigs) {s : FSig} (i : FMem s importSigs),
      importSigs.length ≤ fnSigs.length ∧ (L.liftImp i).idx = fnSigs.length - importSigs.length + i.idx
  | _, .nil, _, _ => by simp [FLib.liftImp]
  | _, .cons L _ _ _ _, _, i => by
    obtain ⟨h1, h2⟩ := FLib.liftImp_idx L i
    simp only [FLib.liftImp, FMem.idx, List.length_cons, h2]; omega

/-- An import of a library, as a member, has no symbol of the library. -/
theorem FLib.name?_liftImp {importSigs : List FSig} :
    ∀ {fnSigs : List FSig} (L : FLib importSigs fnSigs) {s : FSig} (i : FMem s importSigs),
      L.name? (L.liftImp i) = none
  | _, .nil, _, _ => rfl
  | _, .cons L _ _ _ _, _, i => FLib.name?_liftImp L i

/-- The interface of member `i` of the interfaces' signatures is the interface at its index. -/
theorem _root_.Millipede.Comp.X64.IfaceConv.getElem?_at : ∀ (xs : List IfaceConv) {s : FSig} (i : FMem s (IfaceConv.sigs xs)),
    xs[i.idx]? = some (IfaceConv.at xs i).1
  | _ :: _, _, .here => rfl
  | _ :: xs, _, .there i => by simpa [FMem.idx, IfaceConv.at] using Comp.X64.IfaceConv.getElem?_at xs i

namespace ModSrcI

/-- The number in the Lin view of module `m`, compiled with the table `tab`, of the function that a
call of member `mem` reaches: an own member's compiled function once own calls are resolved, and an
import's number among the imports. This is data. -/
def stackIdx (m : ModSrcI) (tab : Mod.TableL) {s : FSig} (mem : FMem s m.ownSigs) : Nat :=
  match m.own.name? mem with
  | some _ => (Mod.layoutL m tab).linIdx mem.idx
  | none => mem.idx - (m.ownSigs.length - m.imports.length)

/-- A call of an import member reaches the import at its index. -/
theorem stackIdx_liftImp (m : ModSrcI) (tab : Mod.TableL) {s : FSig} (i : FMem s (IfaceConv.sigs m.imports)) :
    m.stackIdx tab (m.own.liftImp i) = i.idx := by
  obtain ⟨h1, h2⟩ := FLib.liftImp_idx m.own i
  have hl := IfaceConv.sigs_length m.imports
  unfold stackIdx
  rw [FLib.name?_liftImp]
  simp only [h2]; omega

/-- The import that a call of import member `i` reaches, among imports named as the interfaces,
is one of the interface's name. -/
theorem stackIdx_imp (m : ModSrcI) (tab : Mod.TableL) {imports : List Mod.Sig}
    (h : imports.map (·.name) = m.imports.map (·.decl.name)) {s : FSig} (i : FMem s (IfaceConv.sigs m.imports)) :
    ∃ sg, imports[m.stackIdx tab (m.own.liftImp i)]? = some sg ∧ sg.name = (IfaceConv.at m.imports i).1.decl.name := by
  rw [stackIdx_liftImp]
  have h2 := congrArg (·[i.idx]?) h
  simp only [List.getElem?_map, Comp.X64.IfaceConv.getElem?_at, Option.map_some] at h2
  cases hx : imports[i.idx]? with
  | none => simp [hx] at h2
  | some sg => simp only [hx, Option.map_some] at h2; exact ⟨sg, rfl, Option.some.inj h2⟩

end ModSrcI

/-! ## Calls by body -/

/-- No call by body in module `m`, in a member's body or in the root, names one of the module's
own functions or imports. This is proof-only. -/
def ModSrcI.ByBodyFresh (m : ModSrcI) : Prop :=
  (∀ {s : FSig} (mem : FMem s m.ownSigs) (B : BodyAt m.ownSigs s), m.own.body mem = some B →
    ∀ n ∈ B.body.byBodyNames, n ∉ m.ownNames ++ m.imports.map (·.decl.name)) ∧
  ∀ r, m.root = some r → ∀ n ∈ r.init.byBodyNames ++ r.step.byBodyNames,
    n ∉ m.ownNames ++ m.imports.map (·.decl.name)

end Millipede

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## The counts of the build -/

/-- The stack counts of compiled part `P` of module `m`, with the function that a call of each
member reaches numbered by `fnIdx`: each own member's function and the entry function have open
bounds before the passes within their Core counts, each callee counted at its function's bound, as
`BuildIStackFacts.own` and `BuildIStackFacts.root` ask. This is proof-only. -/
structure StackCounts (m : ModSrcI) (P : Part) (fnIdx : ∀ {s : FSig}, FMem s m.ownSigs → Nat) : Prop where
  /-- each own member's function is within its body's count -/
  own : ∀ (imps : List Export), imps.length = P.base → ∀ {s : FSig} (mem : FMem s m.ownSigs)
    (B : BodyAt m.ownSigs s), m.own.body mem = some B →
    (P.needsPre imps).getD (fnIdx mem) 0 ≤ B.body.callStack x64Linux.frameModel
      ((StackEnv.tabulate m.ownSigs fun mem' => (P.needsPre imps).getD (fnIdx mem') 0).pull B.fnRen)
  /-- the entry function is within the root's count -/
  root : ∀ (imps : List Export), imps.length = P.base → ∀ r, m.root = some r →
    (P.needsPre imps).getD (P.base + P.s.fns.length) 0 ≤ r.stackBound x64Linux.frameModel
      (StackEnv.tabulate m.ownSigs fun mem' => (P.needsPre imps).getD (fnIdx mem') 0)

/-- The part of a module that passed the front of `Mod.build` with the table `tab`, and whose
calls by body name none of its functions and imports, has the stack counts with each member's
function numbered by `ModSrcI.stackIdx`. -/
def BuildLStack.Statement : Prop :=
  ∀ {o : Compile.Options} {m' : ModSrcI} {sigs : String → Option Mod.Sig} {s : Mod.Src} {out₀ : Mod.Out}
    {tab : TableL} (decls : List (String × Mod.Decl)), FrontShape m' s tab →
    compile (x64Tgt o) o s sigs = .ok out₀ → m'.ByBodyFresh →
    StackCounts m' (Part.ofBuild o s out₀ decls) (m'.stackIdx tab)

/-- Every successful `Mod.buildPart` of a part without C functions gives, for the module `m'` its front compiled, a compiled part
with the facts `BuildIFacts`, and, when `m'`'s calls by body name none of its functions and
imports, the facts `BuildIStackFacts` of the same part, given `BuildLStack.Statement`. -/
theorem Mod.buildPart_buildIStackFacts (hstack : BuildLStack.Statement) {o : Compile.Options} {m : ModSrcI}
    {sigs : String → Option Mod.Sig} {out : Mod.Out} (h : buildPart o m sigs = .ok out) (noC : m.cImports = []) :
    ∃ (m' : ModSrcI) (P : Part) (L : BuildILayout m'.ownSigs), (m' = m.optimize (libOptL o) ∨ m' = m) ∧
      BuildIFacts o m' sigs out P L ∧ P.CompiledI ∧ (m'.ByBodyFresh → Nonempty (BuildIStackFacts m' P)) := by
  obtain ⟨-, s, out₀, hf, hc, hcall, rfl⟩ := Mod.buildPart_run h noC
  obtain ⟨m', hm', hf'⟩ := Mod.front_ok hf
  obtain ⟨tab, S⟩ := Mod.frontOf_shape hf'
  have noC' : m'.cImports = [] := by rcases hm' with rfl | rfl <;> simpa [ModSrcI.optimize] using noC
  obtain ⟨F, C⟩ := Mod.buildIFacts_of_front hm' S noC' hc hcall
  refine ⟨m', _, _, hm', F, C, fun hfresh => ?_⟩
  have K := hstack m.decls S hc hfresh
  exact ⟨{ fnIdx := m'.stackIdx tab
           imp := fun i => m'.stackIdx_imp tab F.importNames i
           nodup := by rw [F.importNames]; exact (List.nodup_append.1 S.nodup).2.1
           own := K.own
           root := K.root }⟩

end Millipede.Comp.X64
