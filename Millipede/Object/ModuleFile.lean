module

public import Millipede.Object.Module
public import Millipede.Compile.UnitFile

@[expose] public section

/-!
# Module files

A module is carried between the frontend and the backend, and between the backend and the linker,
in two kinds of file, with the encodings of the unit file. A module unit file holds a module as
the frontend writes it, `Mod.Src`, and starts with the bytes `MPM\0`. A module object file holds a
compiled module, `Mod.Out`, with its object, the signatures it was compiled against and those it
exports, and starts with `MPO\0`. A signature file holds the exported signatures alone and starts
with `MPS\0`; a module that calls into another reads that one's signature file, so that a change of
the other module that keeps its signatures leaves the input of the caller's compile unchanged.

An integer is a tag, 0 for a natural number and 1 for a negative one, followed by the number. An
optional value is a tag, 0 for none and 1 followed by the value. An object is its sections, each
a name, a kind, an alignment, its bytes and its zero bytes, its symbols, each a name, a section, an
offset and whether it is global, and its relocations, each a section, an offset, a kind, a symbol
and an addend. Each file is followed by nothing, and its version follows the magic bytes.

`read_write`, `readOut_writeOut` and `readSigs_writeSigs` prove that reading what the writers
wrote gives back the value.
-/

namespace Millipede.ModuleFile

open UnitFile

/-! ## Integers, pairs and optional values -/

/-- An integer. -/
def encInt : Int → List UInt8 → List UInt8
  | .ofNat n, r => encNat 0 (encNat n r)
  | .negSucc n, r => encNat 1 (encNat n r)

/-- Reads an integer. -/
def decInt : Dec Int := Dec.bind decNat fun
  | 0 => Dec.bind decNat fun n => Dec.pure (.ofNat n)
  | 1 => Dec.bind decNat fun n => Dec.pure (.negSucc n)
  | _ => Dec.fail "bad integer"

theorem decInt_encInt (i : Int) (r : List UInt8) : decInt (encInt i r) = .ok (i, r) := by
  cases i <;> simp [decInt, encInt, Dec.bind, decNat_encNat, Dec.pure]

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

/-- A pair of natural numbers. -/
def encNN (x : Nat × Nat) (r : List UInt8) : List UInt8 := encNat x.1 (encNat x.2 r)

/-- Reads a pair of natural numbers. -/
def decNN : Dec (Nat × Nat) := Dec.bind decNat fun a => Dec.bind decNat fun b => Dec.pure (a, b)

theorem decNN_encNN (x : Nat × Nat) (r : List UInt8) : decNN (encNN x r) = .ok (x, r) := by
  simp [decNN, encNN, Dec.bind, decNat_encNat, Dec.pure]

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

/-- The options of a compile, field by field. -/
def encOptions (o : Compile.Options) (r : List UInt8) : List UInt8 :=
  encOpt encNat o.regs (encBool o.copies (encBool o.idOps (encBool o.jumps
    (encBool o.branches (encOptConfig o.opt (encBool o.fallback r))))))

/-- Reads the options of a compile. -/
def decOptions : Dec Compile.Options :=
  Dec.bind (decOpt decNat) fun regs => Dec.bind decBool fun copies => Dec.bind decBool fun idOps =>
  Dec.bind decBool fun jumps => Dec.bind decBool fun branches =>
  Dec.bind decOptConfig fun opt => Dec.bind decBool fun fallback =>
  Dec.pure { regs, copies, idOps, jumps, branches, opt, fallback }

theorem decOptions_encOptions (o : Compile.Options) (r : List UInt8) :
    decOptions (encOptions o r) = .ok (o, r) := by
  simp [decOptions, encOptions, Dec.bind, decBool_encBool, decOptConfig_encOptConfig,
    decOpt_encOpt _ (fun x _ r => decNat_encNat x r), Dec.pure]

/-- The target and options a module was compiled under. -/
def encOptKey (k : Mod.OptKey) (r : List UInt8) : List UInt8 := encStr k.target (encOptions k.options r)

/-- Reads the target and options a module was compiled under. -/
def decOptKey : Dec Mod.OptKey :=
  Dec.bind decStr fun target => Dec.bind decOptions fun options => Dec.pure { target, options }

theorem decOptKey_encOptKey (k : Mod.OptKey) (r : List UInt8) :
    decOptKey (encOptKey k r) = .ok (k, r) := by
  simp [decOptKey, encOptKey, Dec.bind, decStr_encStr, decOptions_encOptions, Dec.pure]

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

/-- A signature. -/
def encSig (s : Mod.Sig) (r : List UInt8) : List UInt8 :=
  encStr s.name (encNat s.rets (encNat s.frame0 (encNat s.frame
    (encList encNN s.entry (encNats s.live (encNats s.zeros (encNat s.data (encOpt encInt s.pot
      (encStr s.source (encNat s.stack (encList encParamKind s.kinds (encNats s.sizes
      (encNat (retNum s.ret) (encNat s.resSize r))))))))))))))

/-- Reads a signature. -/
def decSig : Dec Mod.Sig :=
  Dec.bind decStr fun name => Dec.bind decNat fun rets =>
  Dec.bind decNat fun frame0 => Dec.bind decNat fun frame => Dec.bind (decList decNN) fun entry =>
  Dec.bind decNats fun live => Dec.bind decNats fun zeros => Dec.bind decNat fun data => Dec.bind (decOpt decInt) fun pot =>
  Dec.bind decStr fun source => Dec.bind decNat fun stack =>
  Dec.bind (decList decParamKind) fun kinds => Dec.bind decNats fun sizes =>
  Dec.bind decRetWay fun ret => Dec.bind decNat fun resSize =>
  Dec.pure { name, rets, frame0, frame, entry, live, zeros, data, pot, source, stack, kinds, sizes, ret, resSize }

theorem decSig_encSig (s : Mod.Sig) (r : List UInt8) : decSig (encSig s r) = .ok (s, r) := by
  simp [decSig, encSig, Dec.bind, decStr_encStr, decNat_encNat, decNats_encNats,
    decList_encList _ (fun x _ r => decNN_encNN x r),
    decOpt_encOpt _ (fun x _ r => decInt_encInt x r), decRetWay_encNat,
    decList_encList _ (fun x _ r => decParamKind_encParamKind x r), Dec.pure]

/-- The tag of a section kind. -/
def kindTag : SecKind → Nat
  | .text => 0 | .rodata => 1 | .data => 2 | .bss => 3

/-- Reads a section kind. -/
def decKind : Dec SecKind := Dec.bind decNat fun
  | 0 => Dec.pure .text | 1 => Dec.pure .rodata | 2 => Dec.pure .data | 3 => Dec.pure .bss
  | _ => Dec.fail "bad section kind"

theorem decKind_enc (k : SecKind) (r : List UInt8) : decKind (encNat (kindTag k) r) = .ok (k, r) := by
  cases k <;> simp [decKind, kindTag, Dec.bind, decNat_encNat, Dec.pure]

/-- A section. -/
def encSection (s : Section) (r : List UInt8) : List UInt8 :=
  encStr s.name (encNat (kindTag s.kind) (encNat s.align (encList encByte s.bytes (encNat s.bssSize r))))

/-- Reads a section. -/
def decSection : Dec Section :=
  Dec.bind decStr fun name => Dec.bind decKind fun kind => Dec.bind decNat fun align =>
  Dec.bind (decList decByte) fun bytes => Dec.bind decNat fun bssSize =>
  Dec.pure { name, kind, align, bytes, bssSize }

theorem decSection_encSection (s : Section) (r : List UInt8) :
    decSection (encSection s r) = .ok (s, r) := by
  simp [decSection, encSection, Dec.bind, decStr_encStr, decNat_encNat, decKind_enc,
    decList_encList _ (fun x _ r => (rfl : decByte (encByte x r) = .ok (x, r))), Dec.pure]

/-- A symbol. -/
def encSymbol (s : Symbol) (r : List UInt8) : List UInt8 :=
  encStr s.name (encNat s.sec (encNat s.offset (encBool s.global r)))

/-- Reads a symbol. -/
def decSymbol : Dec Symbol :=
  Dec.bind decStr fun name => Dec.bind decNat fun sec => Dec.bind decNat fun offset =>
  Dec.bind decBool fun global => Dec.pure { name, sec, offset, global }

theorem decSymbol_encSymbol (s : Symbol) (r : List UInt8) :
    decSymbol (encSymbol s r) = .ok (s, r) := by
  simp [decSymbol, encSymbol, Dec.bind, decStr_encStr, decNat_encNat, decBool_encBool, Dec.pure]

/-- A relocation kind. -/
def encRKind : RelocKind → List UInt8 → List UInt8
  | .pc32, r => encNat 0 r
  | .abs64, r => encNat 1 r
  | .word .branch26, r => encNat 2 r
  | .word .cond19, r => encNat 3 r
  | .word .adr21, r => encNat 4 r
  | .word .page21, r => encNat 5 r
  | .word (.lo12 s), r => encNat 6 (encNat s r)
  | .word .rvB12, r => encNat 7 r
  | .word .rvJ20, r => encNat 8 r
  | .word .rvHi20, r => encNat 9 r
  | .word .rvLo12, r => encNat 10 r

/-- Reads a relocation kind. -/
def decRKind : Dec RelocKind := Dec.bind decNat fun
  | 0 => Dec.pure .pc32 | 1 => Dec.pure .abs64 | 2 => Dec.pure (.word .branch26)
  | 3 => Dec.pure (.word .cond19) | 4 => Dec.pure (.word .adr21) | 5 => Dec.pure (.word .page21)
  | 6 => Dec.bind decNat fun s => Dec.pure (.word (.lo12 s))
  | 7 => Dec.pure (.word .rvB12) | 8 => Dec.pure (.word .rvJ20) | 9 => Dec.pure (.word .rvHi20)
  | 10 => Dec.pure (.word .rvLo12)
  | _ => Dec.fail "bad relocation kind"

theorem decRKind_encRKind (k : RelocKind) (r : List UInt8) : decRKind (encRKind k r) = .ok (k, r) := by
  rcases k with _ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [decRKind, encRKind, Dec.bind, decNat_encNat, Dec.pure]

/-- A relocation. -/
def encReloc (x : Reloc) (r : List UInt8) : List UInt8 :=
  encNat x.sec (encNat x.offset (encRKind x.kind (encStr x.sym (encInt x.addend r))))

/-- Reads a relocation. -/
def decReloc : Dec Reloc :=
  Dec.bind decNat fun sec => Dec.bind decNat fun offset => Dec.bind decRKind fun kind =>
  Dec.bind decStr fun sym => Dec.bind decInt fun addend => Dec.pure { sec, offset, kind, sym, addend }

theorem decReloc_encReloc (x : Reloc) (r : List UInt8) : decReloc (encReloc x r) = .ok (x, r) := by
  simp [decReloc, encReloc, Dec.bind, decNat_encNat, decRKind_encRKind, decStr_encStr,
    decInt_encInt, Dec.pure]

/-- An object. -/
def encObj (o : Obj) (r : List UInt8) : List UInt8 :=
  encList encSection o.sections (encList encSymbol o.symbols (encList encReloc o.relocs r))

/-- Reads an object. -/
def decObj : Dec Obj :=
  Dec.bind (decList decSection) fun sections => Dec.bind (decList decSymbol) fun symbols =>
  Dec.bind (decList decReloc) fun relocs => Dec.pure { sections, symbols, relocs }

theorem decObj_encObj (o : Obj) (r : List UInt8) : decObj (encObj o r) = .ok (o, r) := by
  simp [decObj, encObj, Dec.bind,
    decList_encList _ (fun x _ r => decSection_encSection x r),
    decList_encList _ (fun x _ r => decSymbol_encSymbol x r),
    decList_encList _ (fun x _ r => decReloc_encReloc x r), Dec.pure]

/-- A compiled module's fields. -/
def encOut (m : Mod.Out) (r : List UInt8) : List UInt8 :=
  encStr m.prog (encStr m.name (encOptKey m.opts (encBool m.hasMain
    (encList encSig m.imports (encList encSig m.exports (encList (encList encStr) m.calls
    (encList encObj m.fobjs (encObj m.dobj (encList encStr m.cNames (encOpt encInfo m.info
    (encList (encOpt encDecl) m.expDecls (encList (encOpt encDecl) m.impDecls r))))))))))))

/-- Reads a compiled module's fields. -/
def decOut : Dec Mod.Out :=
  Dec.bind decStr fun prog => Dec.bind decStr fun name => Dec.bind decOptKey fun opts =>
  Dec.bind decBool fun hasMain =>
  Dec.bind (decList decSig) fun imports => Dec.bind (decList decSig) fun exports =>
  Dec.bind (decList (decList decStr)) fun calls => Dec.bind (decList decObj) fun fobjs =>
  Dec.bind decObj fun dobj => Dec.bind (decList decStr) fun cNames =>
  Dec.bind (decOpt decInfo) fun info => Dec.bind (decList (decOpt decDecl)) fun expDecls =>
  Dec.bind (decList (decOpt decDecl)) fun impDecls =>
  Dec.pure ⟨prog, name, opts, hasMain, imports, exports, calls, fobjs, dobj, cNames, info, expDecls,
    impDecls⟩

theorem decOut_encOut (m : Mod.Out) (r : List UInt8) : decOut (encOut m r) = .ok (m, r) := by
  simp [decOut, encOut, Dec.bind, decStr_encStr, decObj_encObj, decOptKey_encOptKey,
    decBool_encBool,
    decOpt_encOpt _ (fun x _ r => decInfo_encInfo x r),
    decList_encList _ (fun x _ r => decOpt_encOpt x (fun y _ r => decDecl_encDecl y r) r),
    decList_encList _ (fun x _ r => decSig_encSig x r),
    decList_encList _ (fun x _ r => decObj_encObj x r),
    decList_encList _ (fun x _ r => decStr_encStr x r),
    decList_encList _ (fun x _ r =>
      decList_encList x (fun y _ r => decStr_encStr y r) r), Dec.pure]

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

/-- The module unit file of `s`. -/
def write (s : Mod.Src) : List UInt8 := writeWith 0x4D encSrc s

/-- Reads a module unit file. -/
def read (bs : List UInt8) : Except String Mod.Src := readWith 0x4D "module unit" decSrc bs

theorem read_write (s : Mod.Src) : read (write s) = .ok s := readWith_writeWith decSrc_encSrc s

/-- The module object file of `m`. -/
def writeOut (m : Mod.Out) : List UInt8 := writeWith 0x4F encOut m

/-- Reads a module object file. -/
def readOut (bs : List UInt8) : Except String Mod.Out := readWith 0x4F "module object" decOut bs

theorem readOut_writeOut (m : Mod.Out) : readOut (writeOut m) = .ok m := readWith_writeWith decOut_encOut m

/-- The signature file of the signatures `ss`. -/
def writeSigs (ss : List Mod.Sig) : List UInt8 := writeWith 0x53 (encList encSig) ss

/-- Reads a signature file. -/
def readSigs (bs : List UInt8) : Except String (List Mod.Sig) :=
  readWith 0x53 "signature" (decList decSig) bs

theorem readSigs_writeSigs (ss : List Mod.Sig) : readSigs (writeSigs ss) = .ok ss :=
  readWith_writeWith (fun a r => decList_encList a (fun x _ r => decSig_encSig x r) r) ss

end Millipede.ModuleFile
