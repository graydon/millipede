module

public import Millipede.Link.BuildISim.Export
public import Millipede.Link.BuildISim.Hook

@[expose] public section

/-!
# A member's machine export meets its interface

An importer calls a member's machine export by the member's interface, and the import that the link
puts in the callee's place passes the export's open Lin call the argument words of the importer's
frame (`argWords`), all of which the export reads, because its type's convention passes them all. When the open call of the
member's function realizes the member at the interface's C argument words within the interface's
charge (`LinRealizes`), the import meets the interface (`ImpIface`): its precondition is the call's
domain, its outcome and clock are an answer of the call, and its stack is the function's open bound
in whole words, which the recorded stack covers.

An answer at the interface's C argument words is an answer at the words the import passes, because
the function takes as many argument words as the interface's convention passes, which the front
checks, so the two lists of words are equal.

## Theorem map

- `IfaceEntry.cArgs_length`: an entry's C argument words number the result address, when there is
  one, and one word per parameter.
- `IfaceEntry.rebase`: an entry of an interface is one from any frame that holds its C argument words
  in their registers (`argFrame`).
- `argWords_getElem?_of_argsAt`: the words an import passes are the entry's on each word it reads.
- `Part.answers_events`: an answer of a compiled part's open call only appends events.
- `memberIface_at`: the conclusion of `MemberIface.Statement` for one export, from the function's
  arity, field by field of `ImpIface`.
- `PartBuilt.exportArity`: the function compiled for an export takes the interface's C words.
- `memberIface_holds`: `MemberIface.Statement`, by `memberIface_at` at the arity
  `PartBuilt.exportArity` gives.
- `memberExport_of_lin`: `MemberExport.Statement` from `MemberLin.Statement`, with `memberFn_holds`,
  `memberIface_holds`, `PartBuilt.exportStack` and the member's declared cost (`ExportCostOk`), which
  turns the realization's bound in body steps into the interface's charge.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## Entries -/

/-- Words that denote an environment under kinds `ks` number one per kind. -/
theorem ArgsDenote.length {h : Flat.Heap} : ∀ {ps : List Ty} {env : Env ps} {ks : List ParamKind}
    {ws : List UInt64} {prev : UInt64}, ArgsDenote h env ks ws prev → ws.length = ks.length
  | _, .nil, [], [], _, _ => rfl
  | _, .cons _ _, _ :: _, _ :: _, _, hd => by simp [ArgsDenote.length hd.2]
  | _, .nil, _ :: _, _, _, hd | _, .nil, [], _ :: _, _, hd => by simp [ArgsDenote] at hd
  | _, .cons _ _, [], _, _, hd | _, .cons _ _, _ :: _, [], _, hd => by simp [ArgsDenote] at hd

/-- The C words of kinds each of one word, from at least as many words, number one per kind. -/
theorem cArgWords_length : ∀ (ks : List ParamKind) (ws : List UInt64), ks.length ≤ ws.length →
    (cArgWords ks ws).length = ks.length
  | [], _, _ => rfl
  | k :: ks, ws, hl => by
    simp only [cArgWords, paramKind_words, List.length_append, List.length_take, List.length_cons] at hl ⊢
    rw [cArgWords_length ks _ (by simp; omega)]
    omega

/-- An entry's C argument words number the result address, when the result comes back through
memory, and one word per parameter. -/
theorem IfaceEntry.cArgs_length {k : Nat} {x : IfaceConv} {ws : List UInt64} {rp : UInt64}
    {h : Flat.Heap} {vs : List UInt64} {env : Env x.params} (E : IfaceEntry k x ws rp h vs env) :
    (x.cArgs ws rp).length = (if x.decl.conv.retPtr then 1 else 0) + x.kinds.length := by
  have hd := E.denotes.length
  have hw : x.words = x.kinds.length := kinds_words_sum x.kinds
  have hl : x.kinds.length ≤ ws.length := by rw [List.length_take] at hd; omega
  have hc := cArgWords_length x.kinds ws hl
  simp only [IfaceConv.cArgs, IfaceConv.way, SigConv.retPtr]
  split <;> simp_all <;> omega

/-- An entry of an interface is one from the frame that holds its C argument words in the registers
above any `k'` preserved locations, since only the entry's registers depend on the frame. -/
theorem IfaceEntry.rebase {k : Nat} {x : IfaceConv} {ws : List UInt64} {rp : UInt64} {h : Flat.Heap}
    {vs : List UInt64} {env : Env x.params} (E : IfaceEntry k x ws rp h vs env) (k' : Nat)
    (hl : (x.cArgs ws rp).length ≤ 6) : IfaceEntry k' x ws rp h (argFrame k' (x.cArgs ws rp)) env :=
  ⟨argsAt_argFrame k' hl, E.denotes, E.disjoint, E.noWrap, E.wf, E.req⟩

/-- The argument words that an import with signature `sg` passes from a frame holding the words
`cargs` in their registers are `cargs` on each word it reads, when the signature takes as many. -/
theorem argWords_getElem?_of_argsAt {k : Nat} {sg : Sig} {cargs vs : List UInt64}
    (hA : ArgsAt k cargs (Flat.Frame.ofList vs)) (hlen : sg.args = cargs.length) {i : Nat}
    (hr : sg.reads i = true) : (argWords k sg vs)[i]? = cargs[i]? := by
  by_cases hi : i < cargs.length
  · have ha := hA i hi
    simp only [Flat.Frame.ofList] at ha
    rw [List.getElem?_eq_getElem (by simpa [argWords_length, hlen] using hi), List.getElem?_eq_getElem hi,
      argWords_getElem]
    simp only [hr, ↓reduceIte, ha]
  · rw [List.getElem?_eq_none (by simp [argWords_length, hlen]; omega), List.getElem?_eq_none (by omega)]

/-! ## Arity -/

/-- The function that a member part compiles for an export takes as many argument words as the
export's interface passes in C: the result address when the result comes back through memory and
one word per parameter. The front refuses an export of more than six C words and checks that the
function of the export's name takes the fixed words and the C words (`Mod.front_exportWords`), and a
compiled part counts as a function's argument words its Lin words past the fixed ones, at most six. -/
theorem PartBuilt.exportArity {o : Compile.Options} {m : ModSrcI}
    {out : Mod.Out} {P : Part} (B : PartBuilt o m out P) (hroot : m.root = none)
    {e : MemberI m.ownSigs} (he : e ∈ m.exports) {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn)
    (hn : P.name j = e.conv.decl.name) :
    P.ar j = (if e.conv.decl.conv.retPtr then 1 else 0) + e.conv.kinds.length := by
  have C := B.compiled
  have ht : P.s.top = none := by simpa [hroot] using B.top
  have L := (PassFacts.of C.run.passes).lengths
  -- function `j` is the unit's function `j`, and its name is the export's
  have hlin : P.s.lin = P.s.fns.map Lin.linFn := by simp [Src.lin, ht]
  have hjl : j < P.s.fns.length := by
    have := (List.getElem?_eq_some_iff.1 hj).1; rw [L.2.2.1, hlin, List.length_map] at this; exact this
  have hnames := Part.outs_names C
  have hlen : j < P.out.exports.length := by
    have := congrArg List.length hnames; simp only [List.length_map, hlin] at this; omega
  have hname : P.name j = P.s.fns[j].name := by
    have := congrArg (·[j]?) hnames
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlen, hlin, List.getElem?_eq_getElem hjl,
      Option.map_some, Option.some.injEq] at this
    rw [Part.name_eq (List.getElem?_eq_getElem hlen), this]; rfl
  -- the front's check gives that function's words
  have hw := Mod.front_exportWords B.front e he
  simp only [Mod.exportWordsOk, Mod.exportWords, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hw
  have hf := hw.2 _ (List.getElem_mem hjl)
  rw [C.arity]
  simp only [Src.words, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some]
  rw [← hname, hn] at hf
  simp only [not_true_eq_false, false_or] at hf
  have h6 := of_decide_eq_true hw.1
  rw [hf]; simp only [IfaceConv.kinds, SigConv.argWords] at h6 ⊢; omega

/-! ## Events -/

/-- An answer of the open call of a compiled part's own function from a running world only appends
events, when its imports do: the answer's world is the world at the end of a run whose calls meet
their imports' preconditions (`CallsMeet.events`). -/
theorem Part.answers_events {P : Part} {I : List Imp} {j : Nat} (hI : ImpsExtend (I : ImpMap))
    {oracle : Oracle} {vs : List UInt64} {h : Flat.Heap} {w : World} {o : Outcome} {clk : Nat}
    (ha : P.answers I j oracle vs h w o clk) : w.events <+: o.world.events := by
  obtain ⟨f, -, ⟨so, root, bytes, hsz, hap, -⟩, H⟩ := ha
  obtain ⟨o', -, -, ⟨n, s, hr, -, -, hwo, -⟩, hC, -, -, ho⟩ := H so root bytes hsz hap
  rw [ho, endOf_world, ← hwo]
  simpa [linEntry] using CallsMeet.events hI hC (a := 0) rfl n s (by simpa using hr)

/-! ## The interface -/

/-- The machine export of a member's function meets the member's interface as an import of every
module, when an answer depends only on the words the function reads, the function takes the
interface's C words, its open call realizes the interface within its charge and its recorded stack
in whole words is within the ceiling. On an importer's entry, the import passes the export's open
call the interface's C words (`argWords_getElem?_of_argsAt`), so its answers are the call's answers
at the interface's words, which the realization gives within the charge. The stack is the function's open
bound in whole words, which the recorded stack covers (`ImpShapeI.stackLe`). -/
theorem memberIface_at {o : Compile.Options} {m : ModSrcI}
    {out : Mod.Out} {P : Part}
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} {imps : List Export}
    (B : PartBuilt o m out P) (hI : ImpsAt m P calleeSems imps) {e : MemberI m.ownSigs}
    {sem : Oracle → Env e.conv.params → World → e.conv.decl.fsig.ret.carrier × World}
    {j : Nat} {fn : Lin.Fn} {sg : Mod.Sig} (hj : P.passes.p[j]? = some fn) (hex : P.exported j fn = true)
    (har : P.ar j = (if e.conv.decl.conv.retPtr then 1 else 0) + e.conv.kinds.length)
    (hshape : ImpShapeI P.k (Compile.x64C P.o) sg (P.exp imps j fn))
    (hreal : LinRealizes P (imps.map (Export.imp P.k)) j e.conv sem
      (fun _ env _ => min (e.conv.decl.callCost.atArgs env) e.conv.decl.callCost.ceil))
    (hstk : 8 * ((sg.stack - 1) / 8 + 1) ≤ e.conv.decl.stackCeil) (k : Nat) :
    ImpIface k e.conv sem e.conv.decl.callCost e.conv.decl.stackCeil ((P.exp imps j fn).imp k) := by
  have C := B.compiled
  have hlen : imps.length = P.base := by simpa using congrArg List.length hI.names
  have h6 := C.ar j fn hj hex
  -- on an importer's entry, the call's answers at the import's words are those at the C words
  have hiff : ∀ oracle ws rp h w vs env, IfaceEntry k e.conv ws rp h vs env → ∀ o clk,
      P.answers (imps.map (Export.imp P.k)) j oracle
        (argWords k (P.sig (imps.map (Export.imp P.k)) j fn) vs) h w o clk ↔
      P.answers (imps.map (Export.imp P.k)) j oracle (e.conv.cArgs ws rp) h w o clk := by
    intro oracle ws rp h w vs env E o clk
    have hcl : (e.conv.cArgs ws rp).length = P.ar j := by rw [E.cArgs_length, har]
    have hag := fun i hr => argWords_getElem?_of_argsAt E.args (sg := P.sig (imps.map (Export.imp P.k)) j fn) hcl.symm (i := i) hr
    -- the function reads every argument word, so the words are the C words
    rw [List.ext_getElem? fun i => hag i rfl]
  -- the realization at the importer's entry, read from the frame of the part's own registers
  have hreal' := fun oracle ws rp h w vs env (E : IfaceEntry k e.conv ws rp h vs env) =>
    hreal oracle ws rp h w _ env (E.rebase P.k (by rw [E.cArgs_length, ← har]; exact h6))
  -- an answer at the import's words exists, and every one is the realization's
  have hans : ∀ oracle ws rp h w vs env, IfaceEntry k e.conv ws rp h vs env →
      P.answers (imps.map (Export.imp P.k)) j oracle
        (argWords k (P.sig (imps.map (Export.imp P.k)) j fn) vs) h w
        ((P.answers (imps.map (Export.imp P.k)) j).mean oracle
          (argWords k (P.sig (imps.map (Export.imp P.k)) j fn) vs) h w)
        (answerOf (P.answers (imps.map (Export.imp P.k)) j) oracle
          (argWords k (P.sig (imps.map (Export.imp P.k)) j fn) vs) h w).2 := by
    intro oracle ws rp h w vs env E
    obtain ⟨o, clk, ha⟩ := (hreal' oracle ws rp h w vs env E).1
    exact answerOf_spec ⟨o, clk, (hiff oracle ws rp h w vs env E o clk).2 ha⟩
  refine
    { pre := fun oracle ws rp h w vs env E => ⟨_, _, hans oracle ws rp h w vs env E⟩
      core := fun oracle ws rp h w vs env E hw =>
        ((hreal' oracle ws rp h w vs env E).2 _ _
          ((hiff oracle ws rp h w vs env E _ _).1 (hans oracle ws rp h w vs env E))).2 hw
      cost := fun oracle ws rp h w vs env E => by
        have hb := ((hreal' oracle ws rp h w vs env E).2 _ _
          ((hiff oracle ws rp h w vs env E _ _).1 (hans oracle ws rp h w vs env E))).1
        show (answerOf _ oracle _ h w).2 + P.cg j - P.cg j ≤ _
        rw [Nat.add_sub_cancel]
        exact hb
      stack := by
        have := hshape.stackLe
        simp only [Export.imp]
        omega
      events := fun oracle vs h w hw hpre =>
        Part.answers_events hI.extend (answerOf_spec (Part.answers_of_dom (fn := fn) hpre)) }

variable {o : Compile.Options} in
/-- Piece P2d holds: it is `memberIface_at` at the function's arity, which `PartBuilt.exportArity`
gives. -/
theorem memberIface_holds : MemberIface.Statement o := by
  intro m out P calleeSems imps _ _ hroot B hI e he sem j fn sg hj hex hn _ _ hshape hreal hstk k
  exact memberIface_at B hI hj hex (B.exportArity hroot he hj hn) hshape hreal hstk k

/-- `MemberExport.Statement` follows from the open piece P2c, `MemberLin.Statement`, because the other
pieces are proved. The member's function and recorded
signature come from P2a. The function's open Lin call realizes the member within its body's steps
(P2c), which the member's declared cost bounds by the interface's charge (`ExportCostOk`) at every
meaning of the imports that meets their postconditions, and the recorded stack is within the
member's static stack (P2e), which the export's ceiling covers. P2d then gives the interface. -/
theorem memberExport_of_lin {o : Compile.Options} (hlin : MemberLin.Statement o) :
    MemberExport.Statement o := by
  intro m out P calleeSems imps hpart hc hroot hB hI hsafe e he hcost hstack
  obtain ⟨j, fn, sg, hj, hex, hn, hsg, hsn, hshape⟩ := memberFn_holds o m out P calleeSems imps hpart hc hroot hB hI e he
  obtain ⟨B, hBd, hcb⟩ := hcost
  -- the body's steps are within the interface's charge, so the realization is within it
  have hreal := (hlin m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn).bound
    (bound' := fun _ env _ => min (e.conv.decl.callCost.atArgs env) e.conv.decl.callCost.ceil)
    fun oracle env w hr => hcb oracle (calleeSems oracle) (hI.meets oracle) env w hr
  exact ⟨P.exp imps j fn, Part.exp_mem imps hj hex, hn,
    memberIface_holds m out P calleeSems imps hpart hc hroot hB hI e he _ j fn sg hj hex hn hsg hsn hshape hreal
      (Nat.le_trans (hB.exportStack hroot he hsg hsn) hstack),
    sg, hsg, hsn, hshape⟩

end Millipede.Comp.X64
