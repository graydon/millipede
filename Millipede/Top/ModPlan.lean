module

public import Millipede.Top.ModFront
public import Millipede.Core.Built

@[expose] public section

/-!
# The module sources of a program split by Lean module

A program whose named functions come from several Lean modules is compiled module by module from
one source per module. A plan of a module names, by their positions in the program's table of
named functions, the module's own functions, the ones it exports and the ones it imports, and
whether it holds the root program. `Mod.Plan.src` turns a plan into the module's source, whose
functions are the table's functions themselves, so an import is the exporting module's own
function. `#mp_mod_srcs` writes the plans of a program and proves the theorem below for them.

Theorem map:
- `Exp.coh_sub`, `FnTable.coh_sub`: coherence with a table passes to a table that finds a subset
  of its functions.
- `FnTable.get?_of_sub`: a table whose functions are among those of a table of distinct names
  finds each of its functions by its name.
- `Mod.Plan.resolved`: plans that the check `Mod.plansOk` accepts give module sources that fit
  together (`Mod.Resolved`): every import is an earlier module's exported own function, every
  module's call sites agree with its functions, no own function shares a name with an import, and
  only the last module holds the root program. It combines the two lemmas above with the
  distinct names and the coherence of the program's library (`Compile.Lib`).
- `Mod.Plan.built`: the same plans over a library whose functions are built (`Compile.Lib.Built`,
  which `mp program` proves as `p.lib_built`) give module sources whose functions are built
  (`Mod.Built`); `Mod.Plan.src_sub`, that a source's functions are functions of the table, feeds
  it and `Mod.Plan.resolved`.
- `Mod.Built.canon`: an own function of a built module source whose result type has no padding has
  a canonical result type, which a link proof asks of the result of an export returned in words.
-/

namespace Millipede

/-- A term coherent with the coherent table `T` is coherent with every table `S` whose names find
in `T` the function they find in `S`. A call that `S` does not name carries the body of `T`'s
function or a body coherent with `T`, which is coherent with `S` by induction. -/
theorem Exp.coh_sub {S T : FnTable} (hT : T.Coh) (hsub : ∀ n g, S.get? n = some g → T.get? n = some g) :
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.Coh T → e.Coh S := by
  intro varTypes t e
  induction e with
  | callB name body _ ih =>
    simp only [Exp.Coh]
    intro hc
    cases hg : S.get? name with
    | some g => rw [hsub name g hg] at hc; exact hc
    | none =>
      simp only []
      cases hf : T.get? name with
      | none => rw [hf] at hc; exact ih hc
      | some f => rw [hf] at hc; subst hc; exact ih (hT name _ hf)
  | callRefB name _ body _ k ihb ihk =>
    simp only [Exp.Coh]
    intro ⟨hc, hk⟩
    refine ⟨?_, ihk hk⟩
    cases hg : S.get? name with
    | some g => rw [hsub name g hg] at hc; exact hc
    | none =>
      simp only []
      cases hf : T.get? name with
      | none => rw [hf] at hc; exact ihb hc
      | some f => rw [hf] at hc; subst hc; exact ihb (hT name _ hf)
  | _ => simp_all [Exp.Coh]

/-- A table whose names find in the coherent table `T` the functions they find in it is
coherent. -/
theorem FnTable.coh_sub {S T : FnTable} (hT : T.Coh)
    (hsub : ∀ n g, S.get? n = some g → T.get? n = some g) : S.Coh :=
  fun n g hg => Exp.coh_sub hT hsub _ (hT n g (hsub n g hg))

/-- A table whose functions are all functions of the table `T` of distinct names finds by each
name the function that `T` finds. -/
theorem FnTable.get?_sub {S T : FnTable} (hT : T.Distinct) (hS : ∀ g ∈ S, g ∈ T) {n : String}
    {g : FnDef} (h : S.get? n = some g) : T.get? n = some g := by
  have := FnTable.get?_name h
  subst this
  exact T.get?_of_mem hT g (hS g (List.mem_of_find?_eq_some h))

/-- A table whose functions are all functions of the table `T` of distinct names finds each of its
functions by its name. -/
theorem FnTable.get?_of_sub {S T : FnTable} (hT : T.Distinct) (hS : ∀ g ∈ S, g ∈ T) {f : FnDef}
    (hf : f ∈ S) : S.get? f.name = some f := by
  cases h : S.get? f.name with
  | none =>
    simp only [FnTable.get?, List.find?_eq_none] at h
    exact absurd (by simp) (h f hf)
  | some g =>
    have h1 := FnTable.get?_sub hT hS h
    rw [T.get?_of_mem hT f (hS f hf)] at h1
    exact h1.symm

namespace Mod

/-- The function that stands at a position past the end of a table. A plan that `plansOk` accepts
names none. -/
def noFn : FnDef := ⟨"", [], .unit, .atom (.lit ())⟩

/-- The function at position `k` of table `T`. -/
def fnAt (T : FnTable) (k : Nat) : FnDef := T[k]?.getD noFn

/-- The body of every function at a position of a coherent table of distinct names agrees with the
table. -/
theorem fnAt_coh {T : FnTable} (hT : T.Coh) (hd : T.Distinct) (k : Nat) : (fnAt T k).body.Coh T := by
  unfold fnAt
  cases h : T[k]? with
  | none => simp [noFn, Exp.Coh]
  | some f => exact hT _ _ (FnTable.get?_of_mem T hd f (List.mem_of_getElem? h))

/-- The plan of one module of a program split by Lean module. This is data, whose functions are
positions in the program's table of named functions. -/
structure Plan where
  /-- the module's name -/
  name : String
  /-- the positions of the module's own functions -/
  own : List Nat
  /-- the positions of the own functions that other modules call -/
  exports : List Nat
  /-- the positions of the functions of other modules that the module calls -/
  imports : List Nat
  /-- whether the module holds the root program -/
  isRoot : Bool
  /-- the declaration that each own function and each import was built from, by table name -/
  decls : List (String × Decl) := []

/-- The reference views of the functions that the program `p` and the functions of its table `T`
call with reference arguments, each name once, from its first call site. -/
def refDefsOf (p : Program) (T : FnTable) : List RefDef :=
  (p.init.refCalls ++ p.step.refCalls ++ T.flatMap (·.body.refCalls)).foldl
    (fun acc d => if acc.any (·.name == d.name) then acc else acc ++ [d]) []

/-- The C functions that the module of plan `pl` declares: those that the library's closed program
reaches when the module holds it, and those that its own functions reach, each once. The kernel
reduces this walk, and compiled code runs `Plan.cImportsT` in its place (`Plan.cImports_eq_T`). -/
def Plan.cImports {p : Program} (l : Compile.Lib p) (pl : Plan) : List (String × CExt) :=
  ((if pl.isRoot then l.lp.closed.cExts else []) ++ pl.own.flatMap fun k => (fnAt l.T k).body.cExts).eraseDups

/-- `Plan.cImports` with each callee of the library's table read once. -/
def Plan.cImportsT {p : Program} (l : Compile.Lib p) (pl : Plan) : List (String × CExt) :=
  ((if pl.isRoot then l.lp.closed.cExtsT l.T else []) ++
    FM.run (FM.flatL pl.own fun k => (fnAt l.T k).body.cExtsT l.T)).eraseDups

/-- The C functions of `Plan.cImportsT` are those that a walk of each body finds, so compiled code
computes `Plan.cImports` over the table. -/
@[csimp] theorem Plan.cImports_eq_T : @Plan.cImports = @Plan.cImportsT := by
  funext p l pl
  simp only [Plan.cImports, Plan.cImportsT, Program.cExtsT_eq l.coh,
    FM.run_eq (FM.flatL_spec (xs := pl.own) fun k _ => Exp.cExtsT_spec l.T l.coh.1 _ (fnAt_coh l.coh.1 l.T_distinct k))]

/-- The source of the module that plan `pl` describes, over the table of the library `l` of the
program `p`. The module declares the C functions that its own functions reach and, when it holds
the root program, those the program reaches and the library's table, over which the front lowers
each of the program's functions once. The root program is the library's closed program, which is
`p` and shares each callee's body among its call sites in memory. -/
def Plan.src (p : Program) (l : Compile.Lib p) (pl : Plan) : ModSrc where
  name := pl.name
  own := pl.own.map (fnAt l.T)
  exports := pl.exports.map fun k => (fnAt l.T k).name
  imports := pl.imports.map (fnAt l.T)
  cImports := Plan.cImports l pl
  root := if pl.isRoot then some l.lp.closed else none
  decls := pl.decls
  refs := (refDefsOf l.lp.closed l.T).filter fun d => (pl.own ++ pl.imports).any fun k => (fnAt l.T k).name == d.name
  tab := some ⟨l.T, l.T_distinct, l.coh.1, fun q h => by
      split at h <;> cases h
      exact l.coh,
    fun f hf => by
      rcases List.mem_append.1 (Mod.extrasOf_sub hf) with h | h <;>
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 h <;> exact fnAt_coh l.coh.1 l.T_distinct k⟩

/-- A function of a program's table and the names of the functions its body calls. This is
data. -/
structure FnCalls where
  /-- the function's name -/
  name : String
  /-- the names of the functions that its body calls, without entering their bodies -/
  calls : List String

/-- The call graph of a program over its table, which the emitter of module sources reads. This is
data. -/
structure CallGraph where
  /-- the names of the functions that `init` and `step` call -/
  root : List String
  /-- each function of the table, in the table's order, with its callees -/
  fns : List FnCalls

/-- The call graph of program `p` over table `T`. -/
def callGraph (p : Program) (T : FnTable) : CallGraph where
  root := (p.init.calls ++ p.step.calls).map (·.name)
  fns := T.map fun f => { name := f.name, calls := f.body.calls.map (·.name) }

/-- Whether plan `pl`, at position `i` of the plans `pls` over a table of `n` functions, names
only positions in the table, exports only its own functions, imports none of them, imports each
function that a plan before it exports, and holds the root program only as the last plan. -/
def planOk (n : Nat) (pls : List Plan) (i : Nat) (pl : Plan) : Bool :=
  (pl.own ++ pl.imports).all (· < n) && pl.exports.all pl.own.contains &&
    pl.imports.all (fun k => !pl.own.contains k && (pls.take i).any (·.exports.contains k)) &&
    (!pl.isRoot || i + 1 == pls.length)

/-- Whether every plan of `pls` passes `planOk` at its position. -/
def plansOk (n : Nat) (pls : List Plan) : Bool :=
  (List.range pls.length).all fun i => match pls[i]? with
    | some pl => planOk n pls i pl
    | none => true

/-- The facts of `planOk`, as propositions. -/
theorem plansOk_at {n : Nat} {pls : List Plan} (h : plansOk n pls = true) {i : Nat} {pl : Plan}
    (hi : pls[i]? = some pl) :
    (∀ k ∈ pl.own ++ pl.imports, k < n) ∧ (∀ k ∈ pl.exports, k ∈ pl.own) ∧
      (∀ k ∈ pl.imports, k ∉ pl.own ∧ ∃ j pl', j < i ∧ pls[j]? = some pl' ∧ k ∈ pl'.exports) ∧
      (pl.isRoot = true → i + 1 = pls.length) := by
  have hlt : i < pls.length := (List.getElem?_eq_some_iff.1 hi).1
  have := List.all_eq_true.1 h i (List.mem_range.2 hlt)
  simp only [hi, planOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, h2, fun k hk => ?_, fun hr => by simpa [hr] using h4⟩
  obtain ⟨hno, pl', hm, he⟩ := h3 k hk
  refine ⟨by simpa using hno, ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
  rw [List.getElem?_take] at hj
  split at hj
  · exact ⟨j, pl', by assumption, hj, by simpa using he⟩
  · cases hj

/-- The function at a position of a table is a function of the table. -/
theorem fnAt_mem {T : FnTable} {k : Nat} (hk : k < T.length) : fnAt T k ∈ T := by
  simp [fnAt, List.getElem?_eq_getElem hk]

/-- In a table of distinct names, the functions at two positions with one name are at one
position. -/
theorem fnAt_inj {T : FnTable} (hT : T.Distinct) {k k' : Nat} (hk : k < T.length) (hk' : k' < T.length)
    (h : (fnAt T k).name = (fnAt T k').name) : k = k' := by
  simp only [fnAt, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.getD_some] at h
  have hp := List.pairwise_iff_getElem.1 hT
  rcases Nat.lt_trichotomy k k' with hl | rfl | hl
  · exact absurd h (hp k k' hk hk' hl)
  · rfl
  · exact absurd h.symm (hp k' k hk' hk hl)

/-- The module sources `ms` fit together, with the root program `p` (proof-only evidence): every
import is an earlier module's exported own function, every module's call sites agree with its own
functions and imports, and so do the root program's, no own function shares a name with an
import of its module, and only the last module holds the root program. -/
structure Resolved (p : Program) (ms : List ModSrc) : Prop where
  /-- each import is an earlier module's exported own function itself -/
  same : ∀ (i : Nat) (m : ModSrc) (f : FnDef), ms[i]? = some m → f ∈ m.imports →
    ∃ (j : Nat) (m' : ModSrc), j < i ∧ ms[j]? = some m' ∧ f.name ∈ m'.exports ∧
      m'.own.get? f.name = some f
  /-- each module's call sites carry the bodies of its own functions and imports -/
  coh : ∀ m ∈ ms, (m.own ++ m.imports).Coh
  /-- no own function has the name of an import of its module -/
  apart : ∀ m ∈ ms, ∀ f ∈ m.imports, m.own.get? f.name = none
  /-- only the last module holds a root program -/
  libs : ∀ m ∈ ms.dropLast, m.root = none
  /-- the module that holds the root program holds `p`, whose call sites agree with the module's
  functions and imports -/
  root : ∀ m ∈ ms, ∀ q, m.root = some q → q = p ∧ q.Coh (m.own ++ m.imports)

/-- Every own function and import of the source of a plan that `plansOk` accepts is a function
of the table. -/
theorem Plan.src_sub {p : Program} {l : Compile.Lib p} {pls : List Plan}
    (hok : plansOk l.T.length pls = true) {i : Nat} {pl : Plan} (hi : pls[i]? = some pl) :
    ∀ g ∈ (pl.src p l).own ++ (pl.src p l).imports, g ∈ l.T := by
  intro g hg
  obtain ⟨h1, -⟩ := plansOk_at hok hi
  simp only [Plan.src, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact fnAt_mem (h1 k (List.mem_append_left _ hk))
  · exact fnAt_mem (h1 k (List.mem_append_right _ hk))

/-- Plans that `plansOk` accepts over the table of a program's library give module sources that
fit together. Every function of a source is a function of the table, whose names are distinct and
which is coherent with the program, so a module finds each of its functions by name and is
coherent (`FnTable.get?_of_sub`, `Exp.coh_sub`); `plansOk` gives each import an earlier exporter
and keeps the imports apart from the own functions. -/
theorem Plan.resolved {p : Program} (l : Compile.Lib p) {pls : List Plan} {n : Nat}
    (hn : l.T.length = n) (hok : plansOk n pls = true) : Resolved p (pls.map (·.src p l)) := by
  subst hn
  have hT : l.T.Distinct := l.distinct
  have hpc : p.Coh l.T := by have := l.coh; rwa [l.closed] at this
  -- every function of a plan's source is a function of the table
  have hsub : ∀ (i : Nat) (pl : Plan), pls[i]? = some pl → ∀ g ∈ (pl.src p l).own ++ (pl.src p l).imports, g ∈ l.T :=
    fun _ _ hi => Plan.src_sub hok hi
  have hget : ∀ (i : Nat) (pl : Plan), pls[i]? = some pl → ∀ n g, ((pl.src p l).own ++ (pl.src p l).imports).get? n = some g →
      l.T.get? n = some g := fun i pl hi _ _ => FnTable.get?_sub hT (hsub i pl hi)
  -- a source of the list is the source of a plan at a position
  have hmem : ∀ m ∈ pls.map (·.src p l), ∃ (i : Nat) (pl : Plan), pls[i]? = some pl ∧ m = pl.src p l := by
    intro m hm
    obtain ⟨pl, hpl, rfl⟩ := List.mem_map.1 hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hpl
    exact ⟨i, pl, hi, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- each import has an earlier exporter, whose own functions find it
    intro i m f hm hf
    simp only [List.getElem?_map] at hm
    cases hi : pls[i]? with
    | none => simp [hi] at hm
    | some pl =>
      simp only [hi, Option.map_some, Option.some.injEq] at hm
      subst hm
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
      obtain ⟨-, -, h3, -⟩ := plansOk_at hok hi
      obtain ⟨-, j, pl', hj, hj', hke⟩ := h3 k hk
      obtain ⟨-, h2', -, -⟩ := plansOk_at hok hj'
      refine ⟨j, pl'.src p l, hj, by simp [hj'], List.mem_map.2 ⟨k, hke, rfl⟩, ?_⟩
      have hS : ∀ g ∈ (pl'.src p l).own, g ∈ l.T := fun g hg => hsub j pl' hj' g (List.mem_append_left _ hg)
      exact FnTable.get?_of_sub hT hS (List.mem_map.2 ⟨k, h2' k hke, rfl⟩)
  · intro m hm
    obtain ⟨i, pl, hi, rfl⟩ := hmem m hm
    exact FnTable.coh_sub hpc.1 (hget i pl hi)
  · -- an import found among the own functions would be an own function of the same position
    intro m hm f hf
    obtain ⟨i, pl, hi, rfl⟩ := hmem m hm
    obtain ⟨h1, -, h3, -⟩ := plansOk_at hok hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
    cases hg : (pl.src p l).own.get? (fnAt l.T k).name with
    | none => rfl
    | some g =>
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hg)
      have := fnAt_inj hT (h1 k (List.mem_append_right _ hk)) (h1 k' (List.mem_append_left _ hk'))
        (FnTable.get?_name hg).symm
      subst this
      exact absurd hk' (h3 _ hk).1
  · intro m hm
    rw [← List.map_dropLast] at hm
    obtain ⟨pl, hpl, rfl⟩ := List.mem_map.1 hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hpl
    rw [List.dropLast_eq_take, List.getElem?_take] at hi
    split at hi
    · obtain ⟨-, -, -, h4⟩ := plansOk_at hok hi
      cases hr : pl.isRoot
      · simp [Plan.src, hr]
      · have := h4 hr; omega
    · cases hi
  · intro m hm q hq
    obtain ⟨i, pl, hi, rfl⟩ := hmem m hm
    simp only [Plan.src] at hq
    split at hq
    · cases hq
      rw [l.closed]
      exact ⟨rfl, FnTable.coh_sub hpc.1 (hget i pl hi), Exp.coh_sub hpc.1 (hget i pl hi) _ hpc.2.1,
        Exp.coh_sub hpc.1 (hget i pl hi) _ hpc.2.2⟩
    · cases hq

/-- The own functions and imports of every module source are built (proof-only evidence): each
parameter type and the result type is built.
`#mp_mod_srcs` proves it of the sources it writes as `p.modSrcs_built`. -/
def Built (ms : List ModSrc) : Prop := ∀ m ∈ ms, ∀ f ∈ m.own ++ m.imports, f.Built

/-- Plans that `plansOk` accepts over a library whose functions are built give module sources whose
functions are built, since each function of a source is a function of the library's table. -/
theorem Plan.built {p : Program} (l : Compile.Lib p) (hb : l.Built) {pls : List Plan} {n : Nat}
    (hn : l.T.length = n) (hok : plansOk n pls = true) : Built (pls.map (·.src p l)) := by
  subst hn
  intro m hm f hf
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.1 hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hpl
  exact hb f (Plan.src_sub hok hi f hf)

/-- An own function of a built module source whose result type has no padding has a canonical
result type, so the bytes that represent its result are the result's encoding. -/
theorem Built.canon {ms : List ModSrc} (hb : Built ms) {m : ModSrc} (hm : m ∈ ms) {g : FnDef}
    (hg : m.own.get? g.name = some g) (hpad : g.ret.data.shape.padFree = true) :
    Data.Canonical g.ret.carrier :=
  (hb m hm g (List.mem_append_left _ (List.mem_of_find?_eq_some hg))).canon hpad

end Mod

end Millipede
