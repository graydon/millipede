import Lean
open Lean

/-! `scripts/agent/map`: prints a compact map of the public declarations of the given modules: kind, name,
one-line type, first doc sentence, line, and which declarations of the same region each theorem's
proof term refers to. Arguments: module names (already expanded by the shell wrapper), then
`--max-tokens N` and `--instances`. -/

structure Decl where
  modIdx : Nat
  name : Name       -- full name, user-facing (private prefix removed)
  kind : String
  line : Nat
  ty : String
  doc : String
  uses : Option (Array Name)  -- none: proof unavailable
  isThm : Bool
  extra : String := ""
  deriving Inhabited

def auxParts : List String :=
  ["proof_", "match_", "eq_", "_eq_", "_sunfold", "_unfold", "eq_def", "below", "brecOn", "rec", "recOn",
   "casesOn", "noConfusion", "noConfusionType", "inj", "injEq", "sizeOf_spec", "binductionOn", "ibelow",
   "binductionOn", "_cstage", "_closed", "_lambda", "_spec", "_boxed", "_rarg", "_elam", "_redArg",
   "_simp_", "_proof_", "_private", "ctorIdx", "ctorElim", "ctorElimType", "toCtorIdx", "sizeOf_eq"]

def isAuxPart (s : String) : Bool :=
  auxParts.any fun p => s == p || (p.endsWith "_" && s.startsWith p) || s.startsWith "_" || s.startsWith "proof_" ||
    s.startsWith "match_" || s.startsWith "eq_" || s.startsWith "_eq_"

def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- Strips auxiliary trailing components (`foo.proof_1` becomes `foo`). -/
partial def baseName (n : Name) : Name :=
  match n with
  | .str p s => if isAuxPart s then baseName p else n
  | .num p _ => baseName p
  | _ => n

def hasAux (n : Name) : Bool :=
  let rec go : Name → Bool
    | .str p s => isAuxPart s || go p
    | .num _ _ => true
    | _ => false
  go (userName n)

def trimS (s : String) : String := s.trimAscii.toString

def collapse (s : String) : String :=
  let (out, _) := s.toList.foldl (init := ("", true)) fun (acc, sp) c =>
    if c.isWhitespace then (acc, true) else ((if sp && !acc.isEmpty then acc.push ' ' else acc).push c, false)
  out

def trunc (s : String) (n : Nat) : String :=
  if s.length ≤ n then s else
    let h := n * 2 / 3
    String.ofList (s.toList.take h) ++ "…" ++ String.ofList (s.toList.drop (s.length - (n - h - 1)))

def firstSentence (s : String) : String :=
  let s := trimS (s.splitOn "\n\n").head!
  let s := collapse s
  let rec go (cs : List Char) (acc : String) : String :=
    match cs with
    | '.' :: ' ' :: _ => acc.push '.'
    | c :: rest => go rest (acc.push c)
    | [] => acc
  let r := go s.toList ""
  if r.length ≤ 170 then r else String.ofList (r.toList.take 169) ++ "…"

def ppExpr' (env : Environment) (ns : Name) (e : Expr) : IO String := do
  let opts : Options := ((({} : Options).setBool `pp.proofs false).setBool `pp.universes false).set `format.width (100000 : Nat)
  let ctx : Core.Context := { fileName := "<map>", fileMap := default, currNamespace := ns, options := opts }
  let act : MetaM Format := Meta.ppExpr e
  let (f, _) ← (act.run' {} {}).toIO ctx { env }
  return collapse (f.pretty 100000)

def ppTy (env : Environment) (ns : Name) (e : Expr) : IO String := do
  try (do let s ← ppExpr' env ns e; pure (trunc s 200)) catch _ => pure "<pp failed>"

def fieldsOf (env : Environment) (ns : Name) (c : InductiveVal) : IO String := do
  try
    let some (.ctorInfo cv) := env.find? c.ctors.head! | return ""
    let opts : Options := (({} : Options).setBool `pp.proofs false).set `format.width (100000 : Nat)
    let ctx : Core.Context := { fileName := "<map>", fileMap := default, currNamespace := ns, options := opts }
    let act : MetaM String := Meta.forallTelescope cv.type fun xs _ => do
      let mut out := #[]
      let mut i := 0
      for x in xs do
        if i ≥ cv.numParams then
          let d ← x.fvarId!.getDecl
          let t ← Meta.ppExpr d.type
          out := out.push s!"{d.userName} : {collapse (t.pretty 100000)}"
        i := i + 1
      return "{ " ++ "; ".intercalate out.toList ++ " }"
    let (r, _) ← (act.run' {} {}).toIO ctx { env }
    return r
  catch _ => return ""

def cmpLCP (a b : Name) : Name :=
  let rec go (x y : List Name) (acc : List Name) : List Name :=
    match x, y with
    | p :: xs, q :: ys => if p == q then go xs ys (p :: acc) else acc.reverse
    | _, _ => acc.reverse
  let ps (n : Name) := (n.components)
  (go (ps a) (ps b) []).foldl (fun n c => n ++ c) Name.anonymous

def String.containsSub (s p : String) : Bool := (s.splitOn p).length > 1

def sectionOf (doc : String) (head : String) : Option String := do
  let lines := doc.splitOn "\n"
  let i ← lines.findIdx? fun l => (trimS l).startsWith head
  let rest := lines.drop i
  let body := rest.tail!.takeWhile fun l => !(l.startsWith "#")
  return trimS (String.intercalate "\n" (rest.head! :: body))

def modDocText (env : Environment) (m : Name) : String × String :=
  match getModuleDoc? env m with
  | none => ("", "")
  | some docs =>
    let all := docs.toList.map (·.doc)
    let first := match all with | d :: _ => d | [] => ""
    let paras := (first.splitOn "\n\n").map trimS |>.filter (· ≠ "")
    -- title paragraph (starts with `#`) then the first prose paragraph
    let head := match paras with
      | t :: p :: _ => if t.startsWith "#" then t ++ "\n" ++ p else t
      | [t] => t
      | [] => ""
    let tm := all.findSome? (sectionOf · "## Theorem map") |>.getD ""
    (head, tm)

structure Opts where
  mods : Array Name := #[]
  maxTokens : Nat := 6000
  instances : Bool := false

def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--max-tokens" :: n :: r, o => match n.toNat? with
    | some k => parseArgs r { o with maxTokens := k }
    | none => .error s!"bad --max-tokens {n}"
  | "--instances" :: r, o => parseArgs r { o with instances := true }
  | a :: r, o => parseArgs r { o with mods := o.mods.push a.toName }

def runCore (env : Environment) (ns : Name) (act : CoreM α) : IO α := do
  let ctx : Core.Context := { fileName := "<map>", fileMap := default, currNamespace := ns }
  let (r, _) ← act.toIO ctx { env }
  return r

structure Cfg where
  uses : Bool := true
  defDocs : Bool := true
  shortDocs : Bool := false
  dropped : Std.HashSet Nat := {}

def relName (ns n : Name) : String :=
  let rec strip : List Name → List Name → List Name
    | p :: ps, q :: qs => if p == q then strip ps qs else q :: qs
    | _, qs => qs
  let r := strip ns.components n.components
  let r := if r.isEmpty then n.components.getLast?.toList else r
  (r.foldl (fun a c => a ++ c) Name.anonymous).toString

def renderDecl (cfg : Cfg) (ns : Name) (d : Decl) : String :=
  let head := s!"{d.kind} {relName ns d.name}" ++ (if d.ty.isEmpty then "" else s!" : {d.ty}") ++
    (if d.extra.isEmpty then "" else s!" {d.extra}")
  let doc := if d.doc.isEmpty || (!cfg.defDocs && !d.isThm) then "" else s!"  -- {d.doc}"
  let line := head ++ doc ++ (if d.line == 0 then "\n" else s!" :{d.line}\n")
  let u := if !cfg.uses || !d.isThm then "" else match d.uses with
    | none => "  uses: (proof unavailable)\n"
    | some us => if us.isEmpty then "" else "  uses: " ++ ", ".intercalate (us.toList.map (fun n => relName ns n)) ++ "\n"
  line ++ u

unsafe def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => do IO.eprintln e; return 2
  if o.mods.isEmpty then IO.eprintln "usage: scripts/agent/map MODULE… [--max-tokens N] [--instances]"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (o.mods.map ({ module := · })) {} (level := .private) (loadExts := true)
  let region : Std.HashSet Nat := o.mods.foldl (fun s m => match env.getModuleIdx? m with
    | some i => s.insert i.toNat | none => s) {}
  for m in o.mods do
    if (env.getModuleIdx? m).isNone then IO.eprintln s!"unknown module {m}"; return 2
  let inRegion (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => region.contains i.toNat | none => false
  -- candidates
  let mut cands : Array (Name × ConstantInfo × String) := #[]
  let mut privs : Std.HashSet Name := {}
  let mut pubs : Std.HashSet Name := {}
  for mi in region.toList do for n in env.header.moduleData[mi]!.constNames do
    let some ci := env.find? n | continue
    if hasAux n || n.isInternalDetail then continue
    if isAuxRecursor env n || isNoConfusion env n || isRecCore env n || Meta.isMatcherCore env n then continue
    if (env.getProjectionFnInfo? n).isSome then continue
    let un := userName n
    let isInst := Meta.isInstanceCore env n
    let kind? : Option String := match ci with
      | .thmInfo _ => some "theorem"
      | .defnInfo _ => some (if isInst then "instance" else if getReducibilityStatusCore env n == .reducible then "abbrev" else "def")
      | .inductInfo _ => some (if isStructure env n then "structure" else "inductive")
      | .opaqueInfo _ => some "opaque"
      | .axiomInfo _ => some "axiom"
      | _ => none
    let some kind := kind? | continue
    if isPrivateName n then privs := privs.insert un; continue
    let instLike := isInst || n.components.any fun c => (c.toString.startsWith "inst" && (c.toString.toList.drop 4).head?.any Char.isUpper)
    if instLike && !o.instances then continue
    if (userName n).components.any (·.toString == "congr_simp") then continue
    unless ci matches .inductInfo _ do pubs := pubs.insert un
    cands := cands.push (n, ci, kind)
  -- module namespaces
  let modNames : Array Name := env.header.moduleNames
  let mut nsOf : Std.HashMap Nat Name := {}
  for mi in region.toList do
    let names := cands.filter (fun (n, _, _) => (env.getModuleIdxFor? n).get!.toNat == mi) |>.map (·.1.getPrefix)
    let mut counts : Std.HashMap Name Nat := {}
    for pre in names do
      let mut cur := Name.anonymous
      for c in pre.components do
        cur := cur ++ c
        counts := counts.insert cur (counts.getD cur 0 + 1)
    let mut best := Name.anonymous
    for (pre, k) in counts.toList do
      if 2 * k ≥ names.size && pre.components.length > best.components.length then best := pre
    nsOf := nsOf.insert mi best
  -- build decls
  let mut decls : Array Decl := #[]
  for (n, ci, kind) in cands do
    let mi := (env.getModuleIdxFor? n).get!.toNat
    let ns := nsOf.getD mi Name.anonymous
    let ty ← if kind == "structure" then pure "" else ppTy env ns ci.type
    let ranges ← runCore env ns (findDeclarationRangesCore? n)
    let line := match ranges with | some r => r.range.pos.line | none => 0
    let doc ← (do let d ← findDocString? env n; pure (d.map firstSentence |>.getD "")) <|> pure ""
    let extra ← match ci with
      | .inductInfo iv =>
        if kind == "structure" then fieldsOf env ns iv
        else pure ("{ " ++ " | ".intercalate (iv.ctors.map fun c => relName n c) ++ " }")
      | _ => pure ""
    let uses : Option (Array Name) := match ci with
      | .thmInfo tv =>
        let acc := tv.value.getUsedConstants.foldl (init := (#[] : Array Name)) fun acc u =>
          if !inRegion u then acc else
          let b := baseName (userName u)
          if b == userName n || !(pubs.contains b || privs.contains b) || acc.contains b then acc else acc.push b
        some acc
      | _ => none
    decls := decls.push { modIdx := mi, name := userName n, kind, line, ty, doc, uses, isThm := ci matches .thmInfo _, extra }
  -- module docs
  let order : Array Nat := (Array.range modNames.size).filter region.contains
  let mut headers : Std.HashMap Nat String := {}
  let mut tmaps : Std.HashMap Nat String := {}
  for mi in order do
    let (h, t) := modDocText env modNames[mi]!
    headers := headers.insert mi h
    tmaps := tmaps.insert mi t
  -- ranks
  let users : Std.HashMap Name Nat := decls.foldl (init := {}) fun m d =>
    (d.uses.getD #[]).foldl (fun m u => m.insert u (m.getD u 0 + 1)) m
  let rank (i : Nat) : Nat :=
    let d := decls[i]!
    let ns := nsOf.getD d.modIdx Name.anonymous
    (if d.doc.isEmpty then 0 else 2) + (if (tmaps.getD d.modIdx "").containsSub (relName ns d.name) then 3 else 0) + users.getD d.name 0
  let render (cfg : Cfg) : String := Id.run do
    let mut out := ""
    for mi in order do
      let ns := nsOf.getD mi Name.anonymous
      out := out ++ s!"== {modNames[mi]!}\n"
      let h := headers.getD mi ""
      let h := if cfg.shortDocs then
        (match h.splitOn "\n" with
         | t :: p :: _ => t ++ "\n" ++ firstSentence p
         | l => "\n".intercalate l) else h
      if !h.isEmpty then out := out ++ h ++ "\n"
      let t := tmaps.getD mi ""
      if !t.isEmpty then out := out ++ t ++ "\n"
      let ds := (Array.range decls.size).filter (fun i => decls[i]!.modIdx == mi && !cfg.dropped.contains i)
      let ds := ds.qsort fun a b => decls[a]!.line < decls[b]!.line
      for i in ds do out := out ++ renderDecl cfg ns decls[i]!
      let nd := (Array.range decls.size).filter (fun i => decls[i]!.modIdx == mi && cfg.dropped.contains i)
      if !nd.isEmpty then out := out ++ s!"  … {nd.size} more declarations dropped\n"
    return out
  let est (s : String) : Nat := (s.length * 2 + 6) / 7
  let mut cfg : Cfg := {}
  let mut out := render cfg
  let mut notes : Array String := #[]
  if est out > o.maxTokens then
    cfg := { cfg with uses := false }; out := render cfg; notes := notes.push "uses lines"
  if est out > o.maxTokens then
    cfg := { cfg with defDocs := false }; out := render cfg; notes := notes.push "docs of non-theorem declarations"
  if est out > o.maxTokens then
    cfg := { cfg with shortDocs := true }; out := render cfg; notes := notes.push "module docs cut to title and first sentence"
  if est out > o.maxTokens then
    let sorted := (Array.range decls.size).qsort fun a b =>
      let ra := rank a; let rb := rank b
      if ra != rb then ra < rb else decls[a]!.line > decls[b]!.line
    let step := max 1 (decls.size / 25)
    let mut k := 0
    while est out > o.maxTokens && k < sorted.size do
      k := min sorted.size (k + step)
      cfg := { cfg with dropped := (sorted.extract 0 k).foldl (·.insert ·) {} }
      out := render cfg
    notes := notes.push s!"{k} of {decls.size} lowest-ranked declarations (rank: doc, in theorem map, users)"
  IO.print out
  if !notes.isEmpty then IO.println s!"[dropped to fit --max-tokens {o.maxTokens}: {", ".intercalate notes.toList}]"
  return 0
