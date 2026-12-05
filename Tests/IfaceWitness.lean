module

public import Tests.IfaceLink
import all Tests.IfaceLink
public import Millipede.Top.ModFrontL
meta import Tests.IfaceLink
meta import Millipede.Top.ModFrontL

@[expose] public section

/-!
# The interface-link premises hold of a real module

The premises that `ModuleSimI` and `ExportRealizes` put on the machine imports of a module are
satisfiable, which this file shows on `bump` of Tests/IfaceLink.lean, whose `&mut` word ends 5
larger. The machine `bump` (`bumpExp`) is written by hand: it reads the word at the address in its
one argument word, writes that word plus 5 back and returns nothing. It meets `bump`'s interface at
every frame slot and every meaning that meets `bump`'s postcondition (`bump_iface`), and it has the
shape of the signature `sgBump` that the compile of `libR`, the module that exports `bump`, records
(`bump_shape`). The module `useR` imports `bump` by that interface and calls it from its root, and
every import of a build of `useR` against `sgBump` is `sgBump` (`useR_imports`). So at the link's
meaning the premises of `ModuleSimI` on the meaning and the machine imports hold with `bumpExp` as
the import (`useR_premises`), and the remaining one, that the machine imports carry the names the
build imports, is checked by evaluation.

The modules are `libI` and `useI` with the reference forms the build asks for, and the `#guard`s
check by evaluation that the build of `libR` exports `sgBump` and that the build of `useR` against
it imports `sgBump` alone.
With `bump`'s machine meaning adding 6, `bump_iface` fails, and with `sgBump` recording a stack of
80 bytes, the `#guard`s and `bump_shape` fail.

## Theorem map

- `bump_iface`: the machine `bump` meets the interface, from `refDenotes_u64` and `bumped_of` for
  the referent and `wr_skip` for every other byte.
- `bump_shape`: the machine `bump` has `sgBump`'s shape, from `bump_owned`, `wr_congr` and
  `wr_skip`.
- `libR_export`: the interface and shape parts of `ExportRealizes` for `libR`'s export, from
  `bump_iface` at `libR`'s meaning (`libR_post`) and `bump_shape`.
- `useR_premises`: `FEnv.Meets` and `FEnv.Extends` at the link's meaning (`linkSems_meets`,
  `linkSems_extends`), and `ImpsIface`, `ImpsShaped` and `ImpsExtend` from `useR_imps`, which reads
  `bump_iface`, `useR_imports`, `bump_shape` and `bumpImp_events`.
-/

namespace Millipede.Tests.IfaceWitness

open Millipede Millipede.Flat Millipede.Comp.X64 Millipede.Tests.IfaceLink

/-- `libI` with the reference shape of `bump`, so that the compile updates its referent in place. -/
def libR : ModSrcI :=
  { libI with members := [{ conv := bumpConv, mem := .here, ref? := some ⟨Ty.unit, _, .mut .nil, rfl⟩ }] }

/-- `useI` whose calls of `bump` are lowered by reference, as its interface passes them. -/
def useR : ModSrcI := useI

/-- The signature of `bump` that `useR`'s interface gives, which its compile imports: the type's
convention with `bump`'s declared stack. -/
def sgBump : Mod.Sig := (Mod.x64Tgt {}).sigOf "bump" bumpConv.decl.conv bumpConv.decl.stackCeil

/-- The fields of `sgBump`: argument word 16 enters in location 8, which is all that is live, and
the declared stack is 208 bytes. -/
def sgBumpFields : Mod.Sig :=
  { name := "bump", rets := 0, frame0 := 17, frame := 11, entry := [(16, 8)], live := [8],
    zeros := List.range 16, pot := some 8, source := "bump", stack := 208, kinds := [.ref true],
    sizes := [8], ret := .none, resSize := 0 }

#guard sgBump == sgBumpFields

-- `libR` exports `bump` at the same signature with its compiled stack, within the declared one.
#guard (Mod.buildPart {} libR).toOption.map (·.exports) == some [{ sgBump with stack := 88 }]
#guard (Mod.buildPart {} useR).toOption.map (·.imports) == some [sgBump]

/-! ## Heap writes -/

/-- A write reads at each address only the byte that the heap holds there. -/
theorem wr_congr {h h' : Heap} {y : UInt64} (hy : h y = h' y) :
    ∀ (A : Nat) (bs : List UInt8), wr h A bs y = wr h' A bs y := by
  intro A bs
  induction bs generalizing h h' A with
  | nil => exact hy
  | cons b bs ih => exact ih (by simp only [Heap.store8]; split <;> simp_all) _

/-- A write leaves an address that none of its bytes lands on as it was. -/
theorem wr_skip {h : Heap} {y : UInt64} :
    ∀ (A : Nat) (bs : List UInt8), (∀ i, i < bs.length → y ≠ UInt64.ofNat (A + i)) → wr h A bs y = h y := by
  intro A bs
  induction bs generalizing h A with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro hy
    simp only [wr]
    rw [ih (A + 1) fun i hi => by
      have := hy (i + 1) (by simp; omega); rwa [show A + (i + 1) = A + 1 + i by omega] at this]
    simp only [Heap.store8, ite_eq_right_iff]
    exact fun e => absurd e (by simpa using hy 0 (by simp))

/-! ## A machine `bump` -/

/-- The bytes that `bump` leaves at address `a` of heap `h`: the little-endian word 5 more than the
word they hold. -/
def bumped (h : Heap) (a : UInt64) : List UInt8 :=
  natBytes 8 ((UInt64.ofNat (natOfBytes (rd h a.toNat 8)) + 5).toNat)

/-- The meaning of a machine `bump`: it writes the word 5 more than the one at the address in its
argument word back to that address, returns no word and leaves the world as it was. -/
def bumpMean : Meaning := fun _ vs h w =>
  match vs with
  | a :: _ => ⟨[], wr h a.toNat (bumped h a), w⟩
  | [] => ⟨[], h, w⟩

/-- The contract of a machine `bump`: one argument word, the address it may write 8 bytes at, no
returned word, `bump`'s declared charge and the stack `sgBump` records. -/
def bumpMSig : Sig where
  args := 1
  rets := 0
  stack := 88
  data := fun vs => match vs with
    | a :: _ => [(a, 8)]
    | [] => []
  cost := fun _ _ _ _ => bumpDecl.ceil

/-- A machine `bump`, written by hand. -/
def bumpExp : Export := ⟨"bump", bumpMSig, bumpMean, 0⟩

/-- `bump`'s interface passes its word by reference and returns nothing. -/
theorem bumpConv_way : bumpConv.way = .none := by decide

/-- Heap `h` holds the word `x` at address `A` exactly when its 8 bytes there are `x`'s. -/
theorem refDenotes_u64 {h : Heap} {A : Nat} {x : UInt64} :
    RefDenotes h .u64 A x ↔ rd h A 8 = natBytes 8 x.toNat := by
  simp only [RefDenotes, Data.reprBytes]
  constructor
  · rintro ⟨B, ⟨_, hB⟩, rfl⟩; exact hB
  · intro e; exact ⟨_, ⟨by simp, e⟩, rfl⟩

/-- `bumped` of a heap that holds `x` at `a` is the bytes of `x + 5`. -/
theorem bumped_of {h : Heap} {a : UInt64} {x : UInt64} (hx : rd h a.toNat 8 = natBytes 8 x.toNat) :
    bumped h a = natBytes 8 (x + 5).toNat := by
  simp only [bumped, hx, natOfBytes_natBytes]
  rw [Nat.mod_eq_of_lt (by simpa using x.toNat_lt), UInt64.ofNat_toNat]

/-- The machine `bump`, as an import of a module whose frames start at slot `k`, meets `bump`'s
interface at every meaning that meets `bump`'s postcondition, within the interface's declared charge
and stack. An entry of the interface lends the referent's 8 bytes at the address in the argument
word, which hold the argument `x`; the meaning writes `x + 5` there, which the postcondition says is
the referent's final value, and leaves every other byte and the world as they were. -/
theorem bump_iface (sem : Oracle → Env bumpConv.params → World → bumpConv.decl.fsig.ret.carrier × World)
    (hpost : ∀ oracle env w, bumpPost env w (sem oracle env w)) (k : Nat) :
    ImpIface k bumpConv sem bumpDecl.callCost bumpDecl.stackCeil (bumpExp.imp k) := by
  -- the argument word the import reads is the referent's address
  have hargs : ∀ ws rp h vs env, IfaceEntry k bumpConv ws rp h vs env →
      ∃ a rest x, ws = a :: rest ∧ env = .cons x .nil ∧ argWords k bumpMSig vs = [a] ∧
        rd h a.toNat 8 = natBytes 8 x.toNat ∧ a.toNat + 8 ≤ 2 ^ 64 := by
    intro ws rp h vs env he
    obtain ⟨hA, hden, -, hnw, -, -, -⟩ := he
    have hw1 : bumpConv.words = 1 := rfl
    have hk : bumpConv.kinds = [.ref true] := rfl
    rw [hw1, hk] at hden
    cases env with
    | cons x env' =>
      cases env'
      rcases ws with _ | ⟨a, rest⟩
      · simp [ArgsDenote] at hden
      · have hc : bumpConv.cArgs (a :: rest) rp = [a] := rfl
        have hl : bumpConv.lent ((a :: rest).take bumpConv.words) rp = [(a.toNat, 8, true)] := rfl
        rw [hc] at hA
        rw [hl] at hnw
        refine ⟨a, rest, x, rfl, rfl, ?_, ?_, hnw _ _ _ (List.mem_singleton_self _)⟩
        · have := hA 0 (by simp)
          show [vs.getD (k + Compile.x64Args.getD 0 0) 0] = [a]
          exact congrArg (· :: []) this
        · simp only [List.take, ArgsDenote, ParamDenotes, ParamKind.argWords] at hden
          exact refDenotes_u64.1 hden.1
  refine ⟨fun _ _ _ _ _ _ _ _ => trivial, ?_, ?_, (by show 8 * ((88 - 1) / 8 + 1) ≤ bumpDecl.stackCeil; decide), ?_⟩
  · intro oracle ws rp h w vs env he hw
    obtain ⟨a, rest, x, rfl, rfl, hv, hx, hwrap⟩ := hargs ws rp h vs env he
    obtain ⟨hw', hr⟩ := hpost oracle (.cons x .nil) w
    -- the outcome writes the bytes of `x + 5` at the referent and returns nothing
    have hout : (bumpExp.imp k).mean oracle vs h w = ⟨[], wr h a.toNat (natBytes 8 (x + 5).toNat), w⟩ := by
      simp only [Export.imp, bumpExp, hv, bumpMean, bumped_of hx]
    have hl : bumpConv.lent ((a :: rest).take bumpConv.words) rp = [(a.toNat, 8, true)] := rfl
    have hlen : (natBytes 8 (x + 5).toNat).length = 8 := natBytes_length _ _
    rw [hout]
    refine ⟨hw'.symm, fun _ => ?_, fun _ => ?_, fun _ y hy => ?_⟩
    · simp only [IfaceConv.RetAt, bumpConv_way]
    · show RefDenotes _ .u64 a.toNat (sem oracle (.cons x .nil) w).1.2.1 ∧ True
      refine ⟨refDenotes_u64.2 ?_, trivial⟩
      have hb := rd_wr h a.toNat (natBytes 8 (x + 5).toNat) (by rw [hlen]; exact hwrap)
      rw [hlen] at hb
      rw [hr]; exact hb
    · -- a byte outside the referent is not written
      rw [hl] at hy
      have hy' := hy _ _ (List.mem_singleton_self _)
      refine wr_skip _ _ fun i hi e => hy' ?_
      rw [hlen] at hi
      have : y.toNat = a.toNat + i := by
        rw [e, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      simp only [InR]; omega
  · intro oracle ws rp h w vs env he
    simp [Export.imp, bumpExp, bumpMSig, IfaceDecl.callCost, bumpDecl, CostExp.evalArgs]
  · intro oracle vs h w _ _
    simp only [Export.imp, bumpExp]
    generalize argWords k bumpMSig vs = l
    cases l <;> exact List.prefix_refl _

/-- A call of the machine `bump` keeps the world, so it only appends events. -/
theorem bumpImp_events (k : Nat) : ∀ oracle vs h (w : World), w.halted = false → (bumpExp.imp k).pre oracle vs h w →
    w.events <+: ((bumpExp.imp k).mean oracle vs h w).world.events := by
  intro oracle vs h w _ _
  simp only [Export.imp, bumpExp]
  generalize argWords k bumpMSig vs = l
  cases l <;> exact List.prefix_refl _

/-! ## The machine `bump` has the shape of the signature the compile records -/

/-- The bytes `bump` owns with argument word `a` are the 8 from `a`. -/
theorem bump_owned {a y : UInt64} {rest : List UInt64} :
    bumpMSig.Owned (a :: rest) y ↔ ∃ i, i < 8 ∧ y = UInt64.ofNat (a.toNat + i) := by
  simp only [Sig.Owned, bumpMSig, List.mem_singleton, exists_eq_left, Comp.X64.inRange_iff,
    UInt64.ofNat_add, UInt64.ofNat_toNat]

/-- The machine `bump` has the shape of `sgBump`, the signature `libR`'s compile records for `bump`
and `useR`'s compile is compiled against, at the options `{}`. It lends the 8 bytes at its argument
word writable, which its meaning alone reads and writes, and its stack, cost and the signature's
frame, live set and potential fit. -/
theorem bump_shape : ImpShapeI (Compile.x64K {}) (Compile.x64C {}) sgBump bumpExp where
  name := rfl
  rets := rfl
  data args := by cases args <;> rfl
  shared args := by cases args <;> rfl
  fits := ⟨by decide, by decide⟩
  onLent := Export.OnOwned.onLent (e := bumpExp) (by
    intro oracle vs h h' w hl hown _ _
    match vs, hl with
    | [a], _ =>
      -- the bytes read and written are owned, where the two heaps agree
      have hrd : rd h a.toNat 8 = rd h' a.toNat 8 :=
        rd_congr fun i hi => hown _ (bump_owned.2 ⟨i, hi, rfl⟩)
      refine ⟨rfl, rfl, fun y hy => ?_, rfl⟩
      simp only [bumpExp, bumpMean, bumped, hrd]
      exact wr_congr (hown y hy) _ _) (fun args => by cases args <;> rfl)
  preOnLent := Export.PreOnOwned.preOnLent (e := bumpExp) (fun _ _ _ _ _ _ _ => Iff.rfl)
    (fun args => by cases args <;> rfl)
  keeps := by
    intro oracle vs h w y hy
    match vs with
    | [] => rfl
    | a :: rest =>
      refine wr_skip _ _ fun i hi e => hy (bump_owned.2 ⟨i, ?_, e⟩)
      simpa [bumped, natBytes_length] using hi
  retsLen := by intro oracle vs h w _ _ _; cases vs <;> rfl
  reads j hj _ := by
    obtain rfl : j = 0 := by simp [bumpExp, bumpMSig] at hj; omega
    decide
  stack := by decide
  stackLe := by decide
  fit := by decide
  entryLive := by decide
  liveMapped := by decide
  overLe _ _ _ _ := Nat.zero_le _
  pot := by rintro v ⟨⟩; decide

/-! ## The premises of the export and the import -/

/-- `libR`'s meaning of `bump` is `bump`'s body, which meets `bump`'s postcondition (`bump_meets`). -/
theorem libR_post (oracle : Oracle) (env : Env bumpSig.params) (w : World) :
    bumpPost env w ((libR.own.sem oracle .nil).get .here env w) :=
  (bump_meets.meets oracle .nil ⟨trivial, fun m => nomatch m⟩).post env w trivial

/-- The shape part and the interface part of `ExportRealizes` for `libR`'s export of `bump`, with
the machine `bump` in place of the export: for a part of `libR` compiled under the options `{}` that
exports `sgBump`, which `libR`'s build does (the `#guard` above), the machine `bump` meets `bump`'s
interface at `libR`'s meaning at every slot and has the shape of a signature the part exports. -/
theorem libR_export (P : Part) (ho : P.o = {}) (hx : sgBump ∈ P.out.exports) :
    (∀ k, ImpIface k bumpConv (fun oracle => (libR.own.sem oracle .nil).get .here)
      bumpConv.decl.callCost bumpConv.decl.stackCeil (bumpExp.imp k)) ∧
    ∃ sg ∈ P.out.exports, sg.name = bumpConv.decl.name ∧ ImpShapeI P.k (Compile.x64C P.o) sg bumpExp := by
  refine ⟨bump_iface _ libR_post, sgBump, hx, rfl, ?_⟩
  simp only [Part.k, ho]
  exact bump_shape

/-- Every import of a successful build of `useR` is `sgBump`. The build compiled the unit of its
front, whose imports are the signatures that `useR`'s import declarations give their names
(`Mod.importSigs_name`), and its one declaration gives `sgBump`. -/
theorem useR_imports {out : Mod.Out} (hb : Mod.buildPart {} useR = .ok out) :
    ∀ sg ∈ out.imports, sg = sgBump := by
  obtain ⟨s, out₀, -, hc, -, rfl, -⟩ := Mod.buildPart_run hb rfl
  obtain ⟨imps, -, hI, -, himp, -⟩ := Mod.compile_ok hc
  intro sg hsg
  have h := Mod.importSigs_name hI (by simpa [Mod.Out.recordDecls, himp] using hsg)
  -- the one import declaration of `useR` gives `sgBump`
  simp only [Mod.Tgt.importSigs] at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have hall : ∀ y ∈ useR.importDecls, (Mod.x64Tgt {}).sigOf y.1 y.2.1 y.2.2 = sgBump := by
    intro y hy; obtain rfl := List.mem_singleton.1 hy; rfl
  exact hall x (List.mem_of_find?_eq_some hx)

/-- The premises of `ModuleSimI` on the machine imports hold for a part of `useR` built under the options `{}`, with the machine `bump` as its one import, at every meaning of
the import that meets `bump`'s postcondition and only appends events: the import meets `bump`'s
interface (`ImpsIface`), has the shape of every signature of its name the part was compiled against
(`ImpsShaped`) and only appends events (`ImpsExtend`). -/
theorem useR_imps {out : Mod.Out} (hb : Mod.buildPart {} useR = .ok out) (P : Part)
    (hP : P.out = out) (ho : P.o = {}) (calleeSems : Oracle → FEnv (IfaceConv.sigs useR.imports))
    (hM : ∀ oracle, (calleeSems oracle).Meets useR.posts) :
    ImpsIface P.k [bumpExp] useR.imports calleeSems ∧ ImpsShaped P [bumpExp] ∧
      ImpsExtend ([bumpExp].map (Export.imp P.k) : ImpMap) := by
  refine ⟨⟨⟨bumpExp, List.mem_singleton_self _, rfl, bump_iface _ (fun oracle env w => ?_) P.k⟩, trivial⟩,
    fun e he sg hsg _ => ?_, fun g im hg => ?_⟩
  · -- the import's meaning meets `bump`'s postcondition
    have h := (hM oracle).2 .here env w trivial
    revert h
    generalize calleeSems oracle = fs
    cases fs with
    | cons f fs => exact id
  · obtain rfl := List.mem_singleton.1 he
    obtain rfl := useR_imports hb sg (hP ▸ hsg)
    simp only [Part.k, ho]
    exact bump_shape
  · match g, hg with
    | 0, hg =>
      obtain rfl : bumpExp.imp P.k = im := by simpa using hg
      exact bumpImp_events P.k

/-- At the link's meaning of `useI`'s import, which meets `bump`'s postcondition (`linkSems_meets`)
and only appends events (`linkSems_extends`), every premise of `ModuleSimI` holds for a part of
`useR` built, with the machine `bump` as its import. The import names agree by the
`#guard` above, which checks that the build imports `sgBump` alone. -/
theorem useR_premises {out : Mod.Out} (hb : Mod.buildPart {} useR = .ok out) (P : Part)
    (hP : P.out = out) (ho : P.o = {}) :
    let calleeSems := linkSems linkSrc 1 (by decide)
    (∀ oracle, (calleeSems oracle).Meets useR.posts) ∧ (∀ oracle, (calleeSems oracle).Extends) ∧
      ImpsIface P.k [bumpExp] useR.imports calleeSems ∧ ImpsShaped P [bumpExp] ∧
      ImpsExtend ([bumpExp].map (Export.imp P.k) : ImpMap) :=
  ⟨linkSems_meets linkSrc 1 (by decide), linkSems_extends linkSrc 1 (by decide),
    useR_imps hb P hP ho _ (linkSems_meets linkSrc 1 (by decide))⟩

end Millipede.Tests.IfaceWitness
