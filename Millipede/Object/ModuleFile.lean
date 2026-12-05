module

public import Millipede.Object.Module
public import Millipede.Compile.Encode

@[expose] public section

/-!
# Module files

A build unit file (`ModUnit`) carries a module from the frontend to the backend, and this file gives
the encodings of what it holds, a module as the frontend writes it (`Mod.Src`) among them. A file
starts with the bytes `MP`, a tag and a zero byte.

An integer is a tag, 0 for a natural number and 1 for a negative one, followed by the number. An
optional value is a tag, 0 for none and 1 followed by the value. Each file is followed by
nothing, and its version follows the magic bytes. `readWith_writeWith` proves that reading what
`writeWith` wrote gives back the value when the decoder inverts the encoder, as `decSrc_encSrc`
shows of a module.
-/

namespace Millipede.ModuleFile

open UnitFile

/-! ## Integers, pairs and optional values -/

/-- An optional value. -/
def encOpt {α : Type} (e : α → List UInt8 → List UInt8) : Option α → List UInt8 → List UInt8
  | none, r => encNat 0 r
  | some a, r => encNat 1 (e a r)

/-- Reads an optional value. -/
def decOpt {α : Type} (d : Dec α) : Dec (Option α) := Dec.bind decNat fun
  | 0 => Dec.pure none
  | 1 => Dec.bind d fun a => Dec.pure (some a)
  | _ => Dec.fail "bad optional value"

theorem decOpt_encOpt {α : Type} {e : α → List UInt8 → List UInt8} {d : Dec α} (x : Option α)
    (h : ∀ a, x = some a → ∀ r, d (e a r) = .ok (a, r)) (r : List UInt8) :
    decOpt d (encOpt e x r) = .ok (x, r) := by
  cases x with
  | none => simp [decOpt, encOpt, Dec.bind, decNat_encNat, Dec.pure]
  | some a => simp [decOpt, encOpt, Dec.bind, decNat_encNat, h a rfl, Dec.pure]

/-- A list of natural numbers. -/
def encNats (l : List Nat) (r : List UInt8) : List UInt8 := encList encNat l r

/-- Reads a list of natural numbers. -/
def decNats : Dec (List Nat) := decList decNat

theorem decNats_encNats (l : List Nat) (r : List UInt8) : decNats (encNats l r) = .ok (l, r) :=
  decList_encList l (fun x _ r => decNat_encNat x r) r

/-! ## Module units -/

/-- The ledger's facts of one target. -/
def encFact (x : String × Nat × Nat × Nat) (r : List UInt8) : List UInt8 :=
  encStr x.1 (encNat x.2.1 (encNat x.2.2.1 (encNat x.2.2.2 r)))

/-- Reads the ledger's facts of one target. -/
def decFact : Dec (String × Nat × Nat × Nat) :=
  Dec.bind decStr fun t => Dec.bind decNat fun s => Dec.bind decNat fun c0 =>
  Dec.bind decNat fun c1 => Dec.pure (t, s, c0, c1)

theorem decFact_encFact (x : String × Nat × Nat × Nat) (r : List UInt8) :
    decFact (encFact x r) = .ok (x, r) := by
  simp [decFact, encFact, Dec.bind, decNat_encNat, decStr_encStr, Dec.pure]

/-- The passes of a compile: its rounds, the passes on and the callees `inline` leaves. -/
def encOptConfig (c : Opt.Config) (r : List UInt8) : List UInt8 :=
  encNat c.rounds (encList encStr c.on (encList encStr c.noInline r))

/-- Reads the passes of a compile. -/
def decOptConfig : Dec Opt.Config :=
  Dec.bind decNat fun rounds => Dec.bind (decList decStr) fun on =>
  Dec.bind (decList decStr) fun noInline => Dec.pure { rounds, on, noInline }

theorem decOptConfig_encOptConfig (c : Opt.Config) (r : List UInt8) :
    decOptConfig (encOptConfig c r) = .ok (c, r) := by
  simp [decOptConfig, encOptConfig, Dec.bind, decNat_encNat,
    decList_encList _ (fun x _ r => decStr_encStr x r), Dec.pure]

/-- What the ledger prints. -/
def encInfo (i : Mod.Info) (r : List UInt8) : List UInt8 :=
  encStr i.desc (encStr i.safeThm (encList encStr i.externs (encList encFact i.facts r)))

/-- Reads what the ledger prints. -/
def decInfo : Dec Mod.Info :=
  Dec.bind decStr fun desc => Dec.bind decStr fun safeThm =>
  Dec.bind (decList decStr) fun externs => Dec.bind (decList decFact) fun facts =>
  Dec.pure { desc, safeThm, externs, facts }

theorem decInfo_encInfo (i : Mod.Info) (r : List UInt8) : decInfo (encInfo i r) = .ok (i, r) := by
  simp [decInfo, encInfo, Dec.bind, decStr_encStr,
    decList_encList _ (fun x _ r => decStr_encStr x r),
    decList_encList _ (fun x _ r => decFact_encFact x r), Dec.pure]

/-- The entry function: the main statement, its frame and its data block's bytes. -/
def encTop (x : Mod.Top) (r : List UInt8) : List UInt8 :=
  UnitFile.encTop x.main (encNat x.frame (encNat x.data r))

/-- Reads the entry function. -/
def decTop : Dec Mod.Top :=
  Dec.bind UnitFile.decTop fun main => Dec.bind decNat fun frame => Dec.bind decNat fun data =>
  Dec.pure { main, frame, data }

theorem decTop_encTop (x : Mod.Top) (r : List UInt8) :
    decTop (encTop x r) = .ok (x, r) := by
  simp [decTop, encTop, Dec.bind, UnitFile.decTop_encTop, decNat_encNat, Dec.pure]

/-- A declaration: its name and its hash. -/
def encDecl (d : Mod.Decl) (r : List UInt8) : List UInt8 := encStr d.name (encU64 d.hash r)

/-- Reads a declaration. -/
def decDecl : Dec Mod.Decl :=
  Dec.bind decStr fun name => Dec.bind decU64 fun hash => Dec.pure { name, hash }

theorem decDecl_encDecl (d : Mod.Decl) (r : List UInt8) : decDecl (encDecl d r) = .ok (d, r) := by
  simp [decDecl, encDecl, Dec.bind, decStr_encStr, decU64_encU64, Dec.pure]

/-- A table name with its declaration. -/
def encNamedDecl (x : String × Mod.Decl) (r : List UInt8) : List UInt8 := encStr x.1 (encDecl x.2 r)

/-- Reads a table name with its declaration. -/
def decNamedDecl : Dec (String × Mod.Decl) :=
  Dec.bind decStr fun n => Dec.bind decDecl fun d => Dec.pure (n, d)

theorem decNamedDecl_encNamedDecl (x : String × Mod.Decl) (r : List UInt8) :
    decNamedDecl (encNamedDecl x r) = .ok (x, r) := by
  simp [decNamedDecl, encNamedDecl, Dec.bind, decStr_encStr, decDecl_encDecl, Dec.pure]

/-- The number that encodes a parameter kind. -/
def kindNum : ParamKind → Nat
  | .word => 0 | .ref false => 1 | .ref true => 2 | .slice false => 3 | .slice true => 4

/-- Reads a parameter kind. -/
def decParamKind : Dec ParamKind := Dec.bind decNat fun
  | 0 => Dec.pure .word | 1 => Dec.pure (.ref false) | 2 => Dec.pure (.ref true)
  | 3 => Dec.pure (.slice false) | 4 => Dec.pure (.slice true)
  | _ => Dec.fail "bad parameter kind"

/-- A parameter kind. -/
def encParamKind (k : ParamKind) (r : List UInt8) : List UInt8 := encNat (kindNum k) r

theorem decParamKind_encParamKind (k : ParamKind) (r : List UInt8) :
    decParamKind (encParamKind k r) = .ok (k, r) := by
  rcases k with _ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    simp [decParamKind, encParamKind, kindNum, Dec.bind, decNat_encNat, Dec.pure]

/-- The number that encodes a way of returning a result. -/
def retNum : RetWay → Nat
  | .words => 0 | .ptr => 1 | .none => 2

/-- Reads a way of returning a result. -/
def decRetWay : Dec RetWay := Dec.bind decNat fun
  | 0 => Dec.pure .words | 1 => Dec.pure .ptr | 2 => Dec.pure .none
  | _ => Dec.fail "bad result way"

theorem decRetWay_encNat (w : RetWay) (r : List UInt8) :
    decRetWay (encNat (retNum w) r) = .ok (w, r) := by
  cases w <;> simp [decRetWay, retNum, Dec.bind, decNat_encNat, Dec.pure]

/-- A convention: its parameter kinds and sizes, and its result's way and size. -/
def encConv (c : SigConv) (r : List UInt8) : List UInt8 :=
  encList encParamKind c.kinds (encNats c.sizes (encNat (retNum c.ret) (encNat c.resSize r)))

/-- Reads a convention. -/
def decConv : Dec SigConv :=
  Dec.bind (decList decParamKind) fun kinds => Dec.bind decNats fun sizes =>
  Dec.bind decRetWay fun ret => Dec.bind decNat fun resSize => Dec.pure { kinds, sizes, ret, resSize }

theorem decConv_encConv (c : SigConv) (r : List UInt8) : decConv (encConv c r) = .ok (c, r) := by
  simp [decConv, encConv, Dec.bind, decRetWay_encNat, decNats_encNats, decNat_encNat,
    decList_encList _ (fun x _ r => decParamKind_encParamKind x r), Dec.pure]

/-- A table name with its convention. -/
def encNamedConv (x : String × SigConv) (r : List UInt8) : List UInt8 := encStr x.1 (encConv x.2 r)

/-- Reads a table name with its convention. -/
def decNamedConv : Dec (String × SigConv) :=
  Dec.bind decStr fun n => Dec.bind decConv fun c => Dec.pure (n, c)

theorem decNamedConv_encNamedConv (x : String × SigConv) (r : List UInt8) :
    decNamedConv (encNamedConv x r) = .ok (x, r) := by
  simp [decNamedConv, encNamedConv, Dec.bind, decStr_encStr, decConv_encConv, Dec.pure]

/-- A module unit's fields. -/
def encSrc (s : Mod.Src) (r : List UInt8) : List UInt8 :=
  encStr s.prog (encStr s.name (encList encFn s.fns (encList encStr s.imports
    (encList encStr s.deps (encOpt encTop s.top (encOpt encInfo s.info
    (encList encNamedDecl s.decls (encList encNamedConv s.convs r))))))))

/-- Reads a module unit's fields. -/
def decSrc : Dec Mod.Src :=
  Dec.bind decStr fun prog => Dec.bind decStr fun name =>
  Dec.bind (decList decFn) fun fns => Dec.bind (decList decStr) fun imports =>
  Dec.bind (decList decStr) fun deps => Dec.bind (decOpt decTop) fun top =>
  Dec.bind (decOpt decInfo) fun info => Dec.bind (decList decNamedDecl) fun decls =>
  Dec.bind (decList decNamedConv) fun convs =>
  Dec.pure ⟨prog, name, fns, imports, deps, top, info, decls, convs⟩

theorem decSrc_encSrc (s : Mod.Src) (r : List UInt8) : decSrc (encSrc s r) = .ok (s, r) := by
  simp [decSrc, encSrc, Dec.bind, decStr_encStr,
    decList_encList _ (fun x _ r => decFn_encFn x r),
    decList_encList _ (fun x _ r => decStr_encStr x r),
    decOpt_encOpt _ (fun x _ r => decTop_encTop x r),
    decOpt_encOpt _ (fun x _ r => decInfo_encInfo x r),
    decList_encList _ (fun x _ r => decNamedDecl_encNamedDecl x r),
    decList_encList _ (fun x _ r => decNamedConv_encNamedConv x r), Dec.pure]

/-! ## Signatures and objects -/

/-! ## Files -/

/-- The version of the three formats. -/
def version : Nat := 18

/-- A file of kind `tag`: the magic bytes `MP`, the tag, a zero byte, the version and the value
`enc` writes. -/
def writeWith {α : Type} (tag : UInt8) (enc : α → List UInt8 → List UInt8) (a : α) : List UInt8 :=
  [0x4D, 0x50, tag, 0x00] ++ encNat version (enc a [])

/-- Reads a file of kind `tag` with `dec`, refusing another kind or version, a malformed or
truncated file, and bytes after the value. -/
def readWith {α : Type} (tag : UInt8) (what : String) (dec : Dec α) (bs : List UInt8) :
    Except String α :=
  if bs.take 4 ≠ [0x4D, 0x50, tag, 0x00] then .error s!"not a {what} file"
  else match decNat (bs.drop 4) with
    | .error e => .error e
    | .ok (v, r) =>
      if v ≠ version then .error s!"{what} file: version {v}, but this compiler reads version {version}"
      else match dec r with
        | .error e => .error e
        | .ok (a, []) => .ok a
        | .ok (_, _ :: _) => .error s!"{what} file: bytes after the {what}"

theorem readWith_writeWith {α : Type} {tag : UInt8} {what : String} {enc : α → List UInt8 → List UInt8}
    {dec : Dec α} (h : ∀ a r, dec (enc a r) = .ok (a, r)) (a : α) :
    readWith tag what dec (writeWith tag enc a) = .ok a := by
  simp [readWith, writeWith, decNat_encNat, h]

end Millipede.ModuleFile
