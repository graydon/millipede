module

public import Lean

@[expose] public meta section

/-!
# `#proof_stats`

`#proof_stats` measures the proof library of every `Millipede.*` module in the environment, layer
by layer, and prints the result as tab-separated lines that `scripts/measure/proof-map.sh` turns
into a row of doc/measurements/proof-map.tsv. A layer is the directory below `Millipede/`, such as
`Link`, except that `Link/C`, `Link/Lent`, `Target/X64`, `Target/A64` and `Target/RV64` are layers
of their own.

The command counts, for each layer, its files and lines, its public and private theorems, and the
theorems that no other declaration uses or that exactly one uses. The theorems that `mp def`
generates for a definition, such as its contract, are counted apart and left out of the rest,
pairs included. A declaration uses a theorem when
its type or value mentions it, and auxiliary declarations such as `foo._proof_1` or `foo.match_1`
count as `foo`. A theorem named in the theorem map of its module's documentation, a headline
theorem, and a theorem that proves an open-claim statement are not counted as unused, because a
reader is pointed at them.

It also lists the beside pairs, which are two declarations of one layer named `X` and `X` followed
by one of the suffixes `R`, `C`, `L`, `P`, `T`, `W`, `'`, `2` or `Ref`. Such a pair is often a
general version kept next to the special one it generalises. A pair written in
scripts/measure/pairs-kept.txt, as a line holding the two names and then the reason it stays or
the step that merges it, is reported as kept, and every other pair as unlisted.

Every definition named `X.Statement` is classified. It is proved when a theorem without
hypotheses has its type, conditional when every theorem with its type has hypotheses, and open
otherwise. It is listed when doc/open-claims.md has an entry for it, a line starting
`` - `X.Statement` — ``, and an orphan when it is neither proved nor listed. A statement that is
proved and still listed is reported as a stale entry. The command also says whether a statement
appears in the type of another declaration, which is how an open statement serves as a hypothesis.

Each output line starts with a tag. `ROW` lines are the per-layer counts, `PAIR` and `KEPT` lines
the unlisted and kept beside pairs, `STMT` lines the statements, with a listed entry that names no statement of the library shown
as `not-in-library`, and `USE0` and `USE1` lines the
theorems that no declaration or one declaration uses.
-/

namespace Millipede.Meta.ProofStats

open Lean Elab Command Meta

/-- The layers that are a subdirectory of a top-level directory below `Millipede/`. -/
def splitLayers : List (String × String) :=
  [("Link", "C"), ("Link", "Lent"), ("Target", "X64"), ("Target", "A64"), ("Target", "RV64")]

/-- The layer of a module, if the module is below `Millipede`. A module `Millipede.Link.C.X` is in
layer `Link/C`, and a module `Millipede.Link.X` or `Millipede.Link` in layer `Link`. -/
def layerOf (m : Name) : Option String :=
  match m.components.map (·.toString) with
  | "Millipede" :: a :: b :: _ :: _ => some (if splitLayers.contains (a, b) then a ++ "/" ++ b else a)
  | "Millipede" :: a :: _ => some a
  | _ => none

/-- The module a declaration lives in, which is the main module for a declaration of the current
file. -/
def declModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- The layer of a declaration's module. -/
def declLayer (env : Environment) (n : Name) : Option String := layerOf (declModule env n)

/-- The last components of the theorems that Lean generates for a user declaration, such as the
equation lemmas of a definition and the injectivity lemmas of a constructor. -/
def generatedSuffixes : List String :=
  ["eq_def", "eq_unfold", "induct", "induct_unfolding", "mutual_induct", "fun_cases", "injEq",
   "inj", "sizeOf_spec", "ext_iff", "ext"]

/-- The declaration a constant belongs to, which strips the private prefix and every trailing
auxiliary component, so that `foo._proof_1` and `foo.match_1` belong to `foo`. -/
partial def ownerOf (n : Name) : Name :=
  let rec go (n : Name) : Name :=
    if n.isInternalDetail then
      match n with
      | .anonymous => n
      | .str p _ | .num p _ => go p
    else n
  go (privateToUserName n)

/-- Whether a declaration is written by the user, which excludes auxiliary and generated
declarations, constructors, recursors and structure projections. -/
def isUserDecl (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  let u := privateToUserName n
  !u.isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n &&
    !(env.isProjectionFn n) && !ci.isCtor && !(ci matches .recInfo _) &&
    (match u with
     | .str _ s => !generatedSuffixes.contains s
     | _ => false)

/-- Whether a declaration is one that `mp def f` generates, such as `f.wf`, `f.post` or `f.Safe`,
which is the case when `f.exp` exists. -/
def isMpDefPart (env : Environment) (n : Name) : Bool :=
  match privateToUserName n with
  | .str p _ => env.contains (p.str "exp") || env.contains (mkPrivateName env (p.str "exp"))
  | _ => false

/-- Whether a constant is a user-written theorem of a layer. -/
def isCountedThm (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  ci.isTheorem && (declLayer env n).isSome && isUserDecl env n ci

/-- The backquoted tokens of a text, which are the names a theorem map points at. -/
def backquoted (s : String) : List String :=
  let parts := s.splitOn "`"
  (parts.zipIdx.filter fun (_, i) => i % 2 == 1).map (·.1)

/-- Whether the name, without its private prefix, is the token or ends with `.` and the token. -/
def namedBy (n : Name) (tok : String) : Bool :=
  let s := (privateToUserName n).toString
  s == tok || s.endsWith ("." ++ tok)

/-- The theorems whose proofs are the headline results, exempt from the use counts. -/
def headlines : List Name :=
  [`Millipede.modules_sound_words, `Millipede.compile_sound, `Millipede.compileWith_sound,
   `Millipede.compileModular_sound]

/-- The suffixes that make a beside pair. -/
def pairSuffixes : List String := ["R", "C", "L", "P", "T", "W", "'", "2", "Ref"]

/-- The per-layer counts of one `ROW` line. -/
structure Row where
  /-- the modules of the layer -/
  files : Nat := 0
  /-- the lines of the layer's source files -/
  lines : Nat := 0
  /-- public user-written theorems -/
  thmPublic : Nat := 0
  /-- private user-written theorems -/
  thmPrivate : Nat := 0
  /-- theorems that `mp def` generates, which the other counts leave out -/
  mpDef : Nat := 0
  /-- theorems that no other declaration uses, exemptions removed -/
  use0 : Nat := 0
  /-- theorems that exactly one other declaration uses, exemptions removed -/
  use1 : Nat := 0
  /-- beside pairs of the layer -/
  pairs : Nat := 0
  /-- beside pairs not written in the allowlist -/
  pairsUnlisted : Nat := 0
  /-- `X.Statement` definitions of the layer -/
  statements : Nat := 0
  /-- statements proved by a theorem without hypotheses -/
  proved : Nat := 0
  /-- statements proved only under hypotheses -/
  conditional : Nat := 0
  /-- statements neither proved nor conditional, with an open-claims entry -/
  openListed : Nat := 0
  /-- statements neither proved nor listed -/
  orphan : Nat := 0
  /-- modules whose documentation has a theorem map -/
  mapFiles : Nat := 0

/-- The header of the `ROW` lines. -/
def rowHeader : String :=
  "layer\tfiles\tlines\tthm_public\tthm_private\tmp_def_thms\tuse0\tuse1\tpairs\tpairs_unlisted\tstatements\t\
   proved\tconditional\topen_listed\torphan\ttheorem_map_files"

/-- One `ROW` line. -/
def Row.line (layer : String) (r : Row) : String :=
  "\t".intercalate (layer :: [r.files, r.lines, r.thmPublic, r.thmPrivate, r.mpDef, r.use0, r.use1, r.pairs,
    r.pairsUnlisted, r.statements, r.proved, r.conditional, r.openListed, r.orphan,
    r.mapFiles].map toString)

/-- The sum of two rows. -/
def Row.add (a b : Row) : Row :=
  { files := a.files + b.files, lines := a.lines + b.lines, thmPublic := a.thmPublic + b.thmPublic,
    thmPrivate := a.thmPrivate + b.thmPrivate, mpDef := a.mpDef + b.mpDef, use0 := a.use0 + b.use0, use1 := a.use1 + b.use1,
    pairs := a.pairs + b.pairs, pairsUnlisted := a.pairsUnlisted + b.pairsUnlisted,
    statements := a.statements + b.statements, proved := a.proved + b.proved,
    conditional := a.conditional + b.conditional, openListed := a.openListed + b.openListed,
    orphan := a.orphan + b.orphan, mapFiles := a.mapFiles + b.mapFiles }

/-- The pairs of the allowlist, read from lines `X Y reason`, where `#` starts a comment. -/
def readKept (path : System.FilePath) : IO (List (String × String)) := do
  unless ← path.pathExists do return []
  let ls := (← IO.FS.readFile path).splitOn "\n"
  return ls.filterMap fun l =>
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then none else
    match (l.splitOn " ").filter (!·.isEmpty) with
    | a :: b :: _ => some (a, b)
    | _ => none

/-- The statements that doc/open-claims.md lists as entries `` - `X.Statement` — ``. -/
def readListed (path : System.FilePath) : IO (List String) := do
  unless ← path.pathExists do return []
  let ls := (← IO.FS.readFile path).splitOn "\n"
  return ls.filterMap fun l =>
    if !l.startsWith "- `" then none else
    match (l.drop 3).toString.splitOn "`" with
    | n :: rest :: _ => if n.endsWith ".Statement" && rest.startsWith " —" then some n else none
    | _ => none

/-- Whether a listed entry names the statement `n`, which it does when `n` is the entry or ends
with `.` and the entry, because a statement inside a namespace is listed by a shorter name. -/
def listedAs (listed : List String) (n : Name) : Bool := listed.any (namedBy n)

/-- What the theorems with a statement's type need: the hypothesis-free ones, and the hypotheses
of the others. -/
structure Proofs where
  /-- some theorem without hypotheses has the statement's type -/
  free : Bool := false
  /-- the theorems that have the statement's type under hypotheses -/
  conditional : Array Name := #[]

/-- Whether the type, read under its binders without unfolding, is an application of a constant
named `X.Statement`. -/
def concludesStatement : Expr → Bool
  | .forallE _ _ b _ => concludesStatement b
  | .mdata _ b => concludesStatement b
  | e => match e.getAppFn with
    | .const c _ => c.isStr && c.getString! == "Statement"
    | _ => false

/-- The statement that a theorem's type concludes, and whether the theorem has a hypothesis,
which is a binder whose type is a proposition. -/
def conclusion (ty : Expr) : MetaM (Option (Name × Bool)) :=
  forallTelescope ty fun xs body => do
    let .const c _ := body.getAppFn | return none
    unless c.isStr && c.getString! == "Statement" do return none
    let mut hyp := false
    for x in xs do
      if ← isProp (← inferType x) then hyp := true
    return some (c, hyp)

/-- `#proof_stats` prints the measurements that the module doc describes. -/
syntax (name := proofStatsCmd) "#proof_stats" : command

elab_rules : command
  | `(#proof_stats) => do
    let env ← getEnv
    let kept ← readKept "scripts/measure/pairs-kept.txt"
    let listed ← readListed "doc/open-claims.md"
    let ours := env.constants.toList.filter fun (n, _) => (declLayer env n).isSome
    -- The theorem-map tokens of each module that has a theorem map.
    let mut mapToks : Std.HashMap Name (List String) := {}
    let mut rows : Std.HashMap String Row := {}
    for m in env.header.moduleNames do
      let some layer := layerOf m | continue
      let docs := (getModuleDoc? env m).getD #[]
      let text := "\n".intercalate (docs.toList.map (·.doc))
      let hasMap := (text.splitOn "Theorem map").length > 1
      if hasMap then mapToks := mapToks.insert m (backquoted text)
      let path := System.FilePath.mk ("/".intercalate (m.components.map (·.toString)) ++ ".lean")
      let lineCount ← if ← path.pathExists then
          pure ((← IO.FS.readFile path).splitOn "\n").length.pred else pure 0
      let r := rows.getD layer {}
      let mapCount := if hasMap then 1 else 0
      rows := rows.insert layer
        { r with files := r.files + 1, lines := r.lines + lineCount, mapFiles := r.mapFiles + mapCount }
    -- The users of each theorem, by owner, and the declarations whose type mentions a statement.
    let mut users : Std.HashMap Name NameSet := {}
    let mut typeUsers : Std.HashMap Name NameSet := {}
    let counted : NameSet := ours.foldl (init := {}) fun acc (n, ci) =>
      if isCountedThm env n ci then acc.insert n else acc
    for (n, ci) in ours do
      let o := ownerOf n
      for k in ci.type.getUsedConstants do
        if k.isStr && k.getString! == "Statement" && ownerOf k != o then
          typeUsers := typeUsers.alter k fun s => some ((s.getD {}).insert o)
      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for k in used do
        if counted.contains k && ownerOf k != o then
          users := users.alter k fun s => some ((s.getD {}).insert o)
    -- The theorems that conclude a statement, by statement.
    let mut proofs : Std.HashMap Name Proofs := {}
    let mut proving : NameSet := {}
    for (n, ci) in ours do
      unless ci.isTheorem && concludesStatement ci.type do continue
      let some (c, hyp) ← liftTermElabM (conclusion ci.type) | continue
      proving := proving.insert n
      let p := proofs.getD c {}
      proofs := proofs.insert c
        (if hyp then { p with conditional := p.conditional.push n } else { p with free := true })
    -- Theorem counts and use counts.
    let mut out : Array String := #[]
    for (n, ci) in ours do
      unless isCountedThm env n ci do continue
      let some layer := declLayer env n | continue
      let m := declModule env n
      let r := rows.getD layer {}
      if isMpDefPart env n then
        rows := rows.insert layer { r with mpDef := r.mpDef + 1 }
        continue
      let r := if isPrivateName n then { r with thmPrivate := r.thmPrivate + 1 }
        else { r with thmPublic := r.thmPublic + 1 }
      let exempt := headlines.contains n || proving.contains n ||
        (mapToks.getD m []).any (namedBy n)
      let u := ((users.get? n).map (·.size)).getD 0
      let mut r := r
      if !exempt && u ≤ 1 then
        out := out.push s!"USE{u}\t{layer}\t{privateToUserName n}"
        r := if u == 0 then { r with use0 := r.use0 + 1 } else { r with use1 := r.use1 + 1 }
      rows := rows.insert layer r
    -- Beside pairs.
    let named : Std.HashMap Name String := ours.foldl (init := {}) fun acc (n, ci) =>
      if isUserDecl env n ci && !isMpDefPart env n then
        match declLayer env n with
        | some l => acc.insert (privateToUserName n) l
        | none => acc
      else acc
    for (x, layer) in named.toList do
      let .str p s := x | continue
      for suf in pairSuffixes do
        let y := Name.str p (s ++ suf)
        unless named.get? y == some layer do continue
        let isKept := kept.contains (x.toString, y.toString)
        out := out.push s!"{if isKept then "KEPT" else "PAIR"}\t{layer}\t{x}\t{y}"
        let r := rows.getD layer {}
        rows := rows.insert layer
          { r with pairs := r.pairs + 1,
                   pairsUnlisted := r.pairsUnlisted + (if isKept then 0 else 1) }
    -- Statements.
    for (n, ci) in ours do
      unless ci.isDefinition && isUserDecl env n ci do continue
      let .str _ "Statement" := privateToUserName n | continue
      let some layer := declLayer env n | continue
      let p := proofs.getD n {}
      let isListed := listedAs listed n
      let hyp := ((typeUsers.get? n).map (·.size)).getD 0
      let status := if p.free then "proved" else if !p.conditional.isEmpty then "conditional"
        else "open"
      let verdict := if p.free && isListed then "stale-entry"
        else if !p.free && !isListed then "orphan" else if isListed then "listed" else "ok"
      let r := rows.getD layer {}
      rows := rows.insert layer
        { r with statements := r.statements + 1,
                 proved := r.proved + (if p.free then 1 else 0),
                 conditional := r.conditional + (if status == "conditional" then 1 else 0),
                 openListed := r.openListed + (if !p.free && isListed then 1 else 0),
                 orphan := r.orphan + (if !p.free && !isListed then 1 else 0) }
      out := out.push s!"STMT\t{layer}\t{privateToUserName n}\t{status}\t{verdict}\t\
        type-users={hyp}\tconditional-on={p.conditional.toList}"
    -- Every entry of the open-claims list must name a statement.
    let stmts := ours.filterMap fun (n, _) =>
      match privateToUserName n with
      | .str _ "Statement" => some n
      | _ => none
    for l in listed do
      unless stmts.any (namedBy · l) do out := out.push s!"STMT\t-\t{l}\tnot-in-library\tlisted"
    let layers := rows.toList.map (·.1) |>.toArray.qsort (· < ·)
    let mut total : Row := {}
    let mut rowLines := #[s!"ROW\t{rowHeader}"]
    for l in layers do
      let r := rows.getD l {}
      total := total.add r
      rowLines := rowLines.push s!"ROW\t{r.line l}"
    rowLines := rowLines.push s!"ROW\t{total.line "total"}"
    logInfo m!"{"\n".intercalate (rowLines ++ out.qsort (· < ·)).toList}"

end Millipede.Meta.ProofStats
