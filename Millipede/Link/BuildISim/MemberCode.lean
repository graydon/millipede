module

public import Millipede.Link.BuildISim.Member
public import Millipede.Link.BuildISim.Parts
public import Millipede.Link.BuildISim.MemberRunImps

/-!
# The code that a member part compiles

The function that `Mod.addFn` compiles for the one member of a member part is the member's statement
`memberStmt` followed by `ret`, and its calls of imports call the imports of their callees' names
(`memberCode_at`). With it, `MemberFlat.Statement` (Link/BuildISim/Member.lean) follows from the open
Flat run of that statement alone (`memberFlat_of_run`).

## Theorem map

- `Flat.lowerMA_sigCalls`: every call in the lowering of a term is a call by signature
  (`Stmt.SigCalls`: empty callee body, no own block), by induction over the term with one
  `@[simp]` lemma per code helper.
- `memberStmt_sigCalls`: the same of the whole function statement, from `lowerMA_sigCalls`,
  `paramEntry_sigCalls` and `padExit_sigCalls`/`padWords_sigCalls` for the exit stores.
- `Flat.Tab.hoistS_sigCalls`: hoisting such a statement appends only import-shaped functions,
  so the build's check `FrontShape.noStub` leaves none.
- `Flat.Tab.foldl_addFnT`: the table's start, the imports' callees added one by one, is those callees.
- `ownSigs_of_part`, `FLib.name?_idx`, `FLib.body_of_name?`, `foldlM_one`: a member part has one
  named member, so `Mod.addMembers` compiles exactly that member.
- `addFn_member`: compiling the member hoists `memberStmt` against the table and adds its function
  (`hoistT_spec`, `addFnT_spec`, `hoistS_sigCalls`); `nameL_last` names that function by its symbol.
- `memberCode_at`: from `frontOf_shape`, `addFn_member`, `FrontShape.noStub` (hoisting added
  nothing), the passes' lengths (the member's is the only function), `Lin.entryCode_of`, and
  `Compiled.call_name` with `nameOf_plain`, `FrontShape.noHash` and `find?_zip_name` for the imports.
- `memberFlat_of_run`: `MemberFlat.Statement` from `MemberRun.Statement` and `memberCode_at`.
-/

@[expose] public section

namespace Millipede.Flat

/-- Every call in the statement is a call by signature: its callee's body is empty and its callee
has no own block, so the callee it hoists is import-shaped (`Tab.Fn.isImport`). -/
def Stmt.SigCalls : Stmt → Prop
  | .seq a b => a.SigCalls ∧ b.SigCalls
  | .ite _ a b => a.SigCalls ∧ b.SigCalls
  | .while p _ b => p.SigCalls ∧ b.SigCalls
  | .call _ _ body _ _ _ data => body = .skip ∧ data = 0
  | _ => True

attribute [simp] Stmt.SigCalls

macro "sigCalls" f:ident : tactic =>
  `(tactic| (intros; first
    | (fun_induction $f:ident <;> simp_all [$f:ident] <;> done)
    | (simp only [$f:ident]; (repeat' split) <;> simp_all <;> done)
    | (unfold $f:ident; (repeat' split) <;> simp_all)))

@[simp] theorem ldSlots_sigCalls (w : Width) (k : Nat) (b : Operand) (o n : Nat) : (ldSlots w k b o n).SigCalls := by sigCalls ldSlots
@[simp] theorem stSlots_sigCalls (w : Width) (b : Operand) (o k n : Nat) : (stSlots w b o k n).SigCalls := by sigCalls stSlots
@[simp] theorem movSlots_sigCalls (k k' n : Nat) : (movSlots k k' n).SigCalls := by sigCalls movSlots
@[simp] theorem copyB_sigCalls (sb : Operand) (so : Nat) (db : Operand) (d n : Nat) : (copyB sb so db d n).SigCalls := by sigCalls copyB
@[simp] theorem copyM_sigCalls (a b n : Nat) : (copyM a b n).SigCalls := by sigCalls copyM
@[simp] theorem foldr_seq_sigCalls {α : Type} (f : α → Stmt) (h : ∀ x, (f x).SigCalls) (l : List α) :
    (l.foldr (fun x c => (f x).seq c) .skip).SigCalls := by
  induction l <;> simp_all
@[simp] theorem writeB1_sigCalls (db : Operand) (d : Nat) (B : List UInt8) : (writeB1 db d B).SigCalls := by sigCalls writeB1
@[simp] theorem writeB_sigCalls (db : Operand) (d : Nat) (B : List UInt8) : (writeB db d B).SigCalls := by sigCalls writeB
@[simp] theorem immSlots_sigCalls (k : Nat) (vs : List UInt64) : (immSlots k vs).SigCalls := by sigCalls immSlots
@[simp] theorem shiftDown_sigCalls (k n : Nat) : (shiftDown k n).SigCalls := by sigCalls shiftDown
@[simp] theorem refStore_sigCalls (n : Nat) : (refStore n).SigCalls := by sigCalls refStore
@[simp] theorem varAddr_sigCalls (l : Loc) (x : Nat) : (varAddr l x).SigCalls := by sigCalls varAddr
@[simp] theorem restCode_sigCalls (tag ls po n' po' m : Nat) : (restCode tag ls po n' po' m).SigCalls := by sigCalls restCode
@[simp] theorem atomTo_sigCalls {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (d : Nat) : (atomTo a locs d).SigCalls := by sigCalls atomTo
@[simp] theorem atomSlots_sigCalls {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (k n : Nat) : (atomSlots a locs k n).SigCalls := by sigCalls atomSlots
@[simp] theorem atomWord_sigCalls {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (k : Nat) : (atomWord a locs k).SigCalls := by sigCalls atomWord
@[simp] theorem atomSlotsS_sigCalls {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (x cnt : Nat) : (atomSlotsS a locs x cnt).SigCalls := by sigCalls atomSlotsS
@[simp] theorem primLoad_sigCalls {varTypes ps : List Ty} (args : Args varTypes ps) (locs : List Loc) : (primLoad args locs).SigCalls := by sigCalls primLoad
@[simp] theorem scrutPre_sigCalls {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (n : Nat) : (scrutPre a locs n).SigCalls := by sigCalls scrutPre
@[simp] theorem elemAddr_sigCalls {varTypes : List Ty} (i : Atom varTypes .usize) (locs : List Loc) (size : Nat) : (elemAddr i locs size).SigCalls := by sigCalls elemAddr
@[simp] theorem pairAddrCode_sigCalls {varTypes : List Ty} (b : Stmt) (h : b.SigCalls) (i j : Atom varTypes .usize) (locs : List Loc) (size : Nat) : (pairAddrCode b i j locs size).SigCalls := by sigCalls pairAddrCode
@[simp] theorem placeAddr_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) : (placeAddr p locs).SigCalls := by
  induction p <;> simp_all [placeAddr]
@[simp] theorem placeAddrD_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) : (placeAddrD p locs).1.SigCalls := by
  induction p <;> simp_all [placeAddrD]
theorem placeCheck_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) : ∀ s, placeCheck p locs = some s → s.SigCalls := by
  induction p <;> intro s hs <;> simp only [placeCheck] at hs <;> (repeat' split at hs) <;>
    first | (obtain rfl := Option.some.inj hs; simp) | cases hs |
      (obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hs; simp_all) | simp_all
@[simp] theorem placeCheck_getD_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) : ((placeCheck p locs).getD .skip).SigCalls := by
  cases h : placeCheck p locs with
  | none => simp
  | some s => simpa using placeCheck_sigCalls p locs s h
@[simp] theorem placeRead_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (d : Nat) : (placeRead p locs d).SigCalls := by sigCalls placeRead
@[simp] theorem placeWrite_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (src : Nat) : (placeWrite p locs src).SigCalls := by sigCalls placeWrite
@[simp] theorem assignW_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (a : Atom varTypes t) (locs : List Loc) (n : Nat) : (assignW p a locs n).SigCalls := by sigCalls assignW
@[simp] theorem borrowSet_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (n : Nat) : (borrowSet p locs n).SigCalls := by sigCalls borrowSet
@[simp] theorem argsTo_sigCalls {varTypes ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat)) (locs : List Loc) (d : Nat) : (argsTo args plan locs d).SigCalls := by sigCalls argsTo
@[simp] theorem argsSlots_sigCalls {varTypes ps : List Ty} (locs : List Loc) (x n : Nat) (args : Args varTypes ps) (plan : List (List Nat)) : (argsSlots locs x n args plan).SigCalls := by
  induction args generalizing plan <;> cases plan <;> simp_all [argsSlots] <;> split <;> simp
@[simp] theorem argsPass_sigCalls {varTypes ps : List Ty} (wp : Nat → Bool) (args : Args varTypes ps) (locs : List Loc) (d j : Nat) : (argsPass wp args locs d j).SigCalls := by
  induction args generalizing d j <;> simp_all [argsPass]; split <;> simp_all
@[simp] theorem ctorSlots_sigCalls {varTypes ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat) × Option Nat) (locs : List Loc) (x n : Nat) : (ctorSlots args plan locs x n).SigCalls := by sigCalls ctorSlots
@[simp] theorem ctorCode_sigCalls {varTypes ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat) × Option Nat) (locs : List Loc) (k n : Nat) : (ctorCode args plan locs k n).SigCalls := by sigCalls ctorCode
theorem fillCode_sigCalls {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) (d W : Nat) (s : Stmt) (h : fillCode? c args d W = some s) : s.SigCalls := by
  simp only [fillCode?] at h; (repeat' split at h) <;>
    first | (obtain rfl := Option.some.inj h; simp) | cases h
theorem copyCode_sigCalls {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) (locs : List Loc) (d W : Nat) (s : Stmt) (h : copyCode? c args locs d W = some s) : s.SigCalls := by
  simp only [copyCode?] at h; (repeat' split at h) <;>
    first | (obtain rfl := Option.some.inj h; simp) | cases h
theorem mkCode_sigCalls {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) (locs : List Loc) (d W : Nat) (s : Stmt) (h : mkCode? c args locs d W = some s) : s.SigCalls := by
  simp only [mkCode?] at h; split at h
  · cases h; exact fillCode_sigCalls c args d W _ (by assumption)
  · exact copyCode_sigCalls c args locs d W s h
@[simp] theorem resultCode_sigCalls {varTypes : List Ty} {p : Ty} (ε α : Ty) (a : Atom varTypes p) (tag : Nat) (tm : Tl) (locs : List Loc) (d : Nat) : (resultCode ε α a tag tm locs d).SigCalls := by sigCalls resultCode
@[simp] theorem extArgs_sigCalls {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) (locs : List Loc) (x : Nat) : (extArgs args locs x).code.SigCalls := by
  induction args generalizing x with
  | bufIn b _ ih => cases b <;> simp [extArgs, extArgs.sliceArg, ih]
  | _ => simp [extArgs, extArgs.sliceArg, *]
@[simp] theorem slotArm_sigCalls (sb : Bool) (p : Ty) (K src cnt n' : Nat) (rest : Loc → Stmt) (h : ∀ l, (rest l).SigCalls) : (slotArm sb p K src cnt n' rest).SigCalls := by sigCalls slotArm
@[simp] theorem memArm_sigCalls (sb : Bool) (p : Ty) (K b o n' : Nat) (rest : Loc → Stmt) (h : ∀ l, (rest l).SigCalls) : (memArm sb p K b o n' rest).SigCalls := by sigCalls memArm
@[simp] theorem restArm_sigCalls (mode : RestMode) (sb : Bool) (q : Ty) (K tag ls po n' : Nat) (rest : Loc → Stmt) (h : ∀ l, (rest l).SigCalls) : (restArm mode sb q K tag ls po n' rest).SigCalls := by sigCalls restArm
@[simp] theorem guardCode_sigCalls {varTypes : List Ty} (g : Guard varTypes) (locs : List Loc) (d : Nat) : (guardCode g locs d).SigCalls := by sigCalls guardCode
@[simp] theorem accInit_sigCalls {varTypes : List Ty} {s : Ty} (la : Loc) (init : Atom varTypes s) (locs : List Loc) : (accInit la init locs).SigCalls := by sigCalls accInit
@[simp] theorem accNext_sigCalls (la lb : Loc) (sz : Nat) : (accNext la lb sz).SigCalls := by sigCalls accNext
@[simp] theorem refWord_sigCalls {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (x : Nat) : (refWord p locs x).SigCalls := by sigCalls refWord
@[simp] theorem rargsCopy_sigCalls {varTypes ps os : List Ty} (wq : Nat → Bool) (args : RArgs varTypes ps os) (locs : List Loc) (a b : Nat) : (rargsCopy wq args locs a b).SigCalls := by
  induction args generalizing a b <;> simp_all [rargsCopy] <;> (repeat' split) <;> (try simp_all)
@[simp] theorem rargsWords_sigCalls {varTypes ps os : List Ty} (wq : Nat → Bool) (args : RArgs varTypes ps os) (locs : List Loc) (a b : Nat) : (rargsWords wq args locs a b).SigCalls := by
  induction args generalizing a b <;> simp_all [rargsWords] <;> (repeat' split) <;> (try simp_all)
@[simp] theorem rargsPass_sigCalls {varTypes ps os : List Ty} (wq : Nat → Bool) (args : RArgs varTypes ps os) (locs : List Loc) (d : Nat) : (rargsPass wq args locs d).SigCalls := by sigCalls rargsPass
@[simp] theorem callSigCode_sigCalls (tg : CallTarget) {varTypes ps : List Ty} (r : Ty) (args : Args varTypes ps) (tm : Tl) (pos : CodePos) : (callSigCode tg r args tm pos).SigCalls := by sigCalls callSigCode
@[simp] theorem sretBody_sigCalls (q save res size : Nat) (body : Stmt) : (sretBody q save res size body).SigCalls ↔ body.SigCalls := by simp [sretBody]

theorem lowerMA_sigCalls {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ an tm pos sρ targets, (lowerMA e an tm pos sρ targets).SigCalls := by
  induction e <;> intro an tm pos sρ targets <;> simp only [lowerMA] <;> (repeat' split) <;>
    (try simp [*, accInit, cntInit, cntTest, cntEnter, flagLoad, accNext, cntNext, pairStore]) <;> (repeat' split) <;> (try simp [*]) <;>
    (try exact mkCode_sigCalls _ _ _ _ _ _ (by assumption))

theorem paramEntry_sigCalls (cw bw : Nat → Bool) (ps : List Ty) :
    ∀ o j, (paramEntry cw bw ps o j).SigCalls := by
  induction ps <;> intro o j <;> simp only [paramEntry] <;> (repeat' split) <;> simp_all

theorem foldr_seq_sigCalls' : ∀ (l : List Stmt), (∀ x ∈ l, x.SigCalls) → (l.foldr Stmt.seq Stmt.skip).SigCalls
  | [], _ => trivial
  | x :: l, h => ⟨h x (by simp), foldr_seq_sigCalls' l fun y hy => h y (by simp [hy])⟩

theorem padWords_sigCalls (base : Operand) : ∀ n off bits, ∀ x ∈ padWords base n off bits, x.SigCalls := by
  have hb : ∀ off bits, ∀ x ∈ padBytes base off bits, x.SigCalls := by
    intro off bits; induction bits generalizing off with
    | nil => simp [padBytes]
    | cons b bs ih =>
      simp only [padBytes, List.mem_append]; rintro x (hx | hx)
      · split at hx <;> simp_all
      · exact ih _ x hx
  have hw : ∀ off bits, ∀ x ∈ padWord base off bits, x.SigCalls := by
    intro off bits; unfold padWord; (repeat' split) <;> simp
  intro n; induction n with
  | zero => exact hb
  | succ n ih =>
    intro off bits x hx; simp only [padWords, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hw _ _ x hx
    · exact ih _ _ x hx

theorem padExit_sigCalls : ∀ {ps os : List Ty} (rm : RModes ps os), ∀ x ∈ rm.padExit, x.SigCalls
  | _, _, .nil => by simp [RModes.padExit]
  | _, _, .own m => padExit_sigCalls m
  | _, _, .shr m => padExit_sigCalls m
  | _, _, .mut m => by
    simp only [RModes.padExit, List.mem_append]
    rintro x (hx | hx)
    · exact padWords_sigCalls _ _ _ _ x hx
    · exact padExit_sigCalls m x hx

end Millipede.Flat

namespace Millipede.Flat.Tab

/-- Hoisting a statement whose calls are all calls by signature adds only import-shaped functions. -/
theorem hoistS_sigCalls : ∀ (s : Flat.Stmt) (fs : List Fn), s.SigCalls →
    ∃ more, (hoistS s fs).2 = fs ++ more ∧ ∀ f ∈ more, f.isImport = true
  | .seq a b, fs, h | .ite _ a b, fs, h | .while a _ b, fs, h => by
    obtain ⟨xa, ha, ia⟩ := hoistS_sigCalls a fs h.1
    obtain ⟨xb, hb, ib⟩ := hoistS_sigCalls b (hoistS a fs).2 h.2
    refine ⟨xa ++ xb, by simp only [hoistS]; rw [hb, ha, List.append_assoc], fun f hf => ?_⟩
    rcases List.mem_append.1 hf with hf | hf
    · exact ia f hf
    · exact ib f hf
  | .call _ _ body _ _ _ _, fs, h => by
    obtain ⟨rfl, rfl⟩ := h
    simp only [hoistS]
    rcases addFn_cases ⟨_, _, .skip, _, _, 0⟩ fs with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact ⟨[], by simp, by simp⟩
    · exact ⟨[_], rfl, by simp [Fn.isImport]⟩
  | .skip, fs, _ | .mov .., fs, _ | .bin .., fs, _ | .load .., fs, _ | .store .., fs, _ | .ext .., fs, _
  | .tick _, fs, _ | .block _, fs, _ => ⟨[], by simp [hoistS], by simp⟩

theorem findFn_none (fn : Fn) : ∀ fs : List Fn, fn ∉ fs → findFn fn fs = none
  | [], _ => rfl
  | f :: fs, h => by
    simp only [List.mem_cons, not_or] at h
    simp [findFn, Ne.symm h.1, findFn_none fn fs h.2]

/-- Adding distinct functions, none of them in the table, one by one appends them. -/
theorem foldl_addFnT : ∀ (fs : List Fn) (t : FnTab), t.Good → fs.Nodup → (∀ f ∈ fs, f ∉ t.fns.toList) →
    (fs.foldl (fun t f => (addFnT f t).2) t).fns.toList = t.fns.toList ++ fs ∧
      (fs.foldl (fun t f => (addFnT f t).2) t).Good
  | [], t, h, _, _ => ⟨by simp, h⟩
  | f :: fs, t, h, hnd, hout => by
    obtain ⟨-, h2, h3⟩ := addFnT_spec f t h
    have hn : addFn f t.fns.toList = (t.fns.toList.length, t.fns.toList ++ [f]) := by
      simp [addFn, findFn_none f _ (hout f (by simp))]
    rw [hn] at h2
    obtain ⟨e1, e2⟩ := foldl_addFnT fs _ h3 (List.nodup_cons.1 hnd).2 fun g hg => by
      rw [h2]; simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hout g (by simp [hg]), fun e => (List.nodup_cons.1 hnd).1 (e ▸ hg)⟩
    exact ⟨by simp only [List.foldl_cons, e1, h2, List.append_assoc, List.singleton_append], e2⟩

end Millipede.Flat.Tab

namespace Millipede

/-- A library cannot have fewer signatures than its imports. -/
theorem FLib.imports_le {I : List FSig} : ∀ {fs : List FSig}, FLib I fs → I.length ≤ fs.length
  | _, .nil => Nat.le_refl _
  | _, .cons L _ _ _ _ => Nat.le_succ_of_le (FLib.imports_le L)

/-- A named member of a library lies among its own members, which precede the imports. -/
theorem FLib.name?_idx {I : List FSig} : ∀ {fs : List FSig} (L : FLib I fs) {s : FSig} (x : FMem s fs),
    L.name? x ≠ none → x.idx + I.length < fs.length
  | _, .nil, _, _, h => absurd rfl h
  | _, .cons L _ _ _ _, _, .here, _ => by have := FLib.imports_le L; simp [FMem.idx]; omega
  | _, .cons L _ _ _ _, _, .there x, h => by
    have := FLib.name?_idx L x h; simp [FMem.idx]; omega

/-- A named member of a library has a body. -/
theorem FLib.body_of_name? {I : List FSig} : ∀ {fs : List FSig} (L : FLib I fs) {s : FSig} (x : FMem s fs),
    L.name? x ≠ none → ∃ B, L.body x = some B
  | _, .nil, _, _, h => absurd rfl h
  | _, .cons _ _ _ _ _, _, .here, _ => ⟨_, rfl⟩
  | _, .cons L _ _ _ _, _, .there x, h => by
    obtain ⟨B, hB⟩ := FLib.body_of_name? L x h; exact ⟨B.weaken, by simp [FLib.body, hB]⟩

/-- A `foldlM` that leaves its state alone at every element but `x0`, which it meets once, is its
step at `x0`. -/
theorem foldlM_one {α : Type _} {β ε : Type} (f : β → α → Except ε β) (x0 : α) :
    ∀ (L : List α) (init : β), x0 ∈ L → L.Nodup → (∀ x ∈ L, x ≠ x0 → ∀ b, f b x = .ok b) →
      L.foldlM f init = f init x0 := by
  have skip : ∀ (L : List α) b, (∀ x ∈ L, ∀ b, f b x = .ok b) → L.foldlM f b = .ok b := by
    intro L; induction L with
    | nil => intro b _; rfl
    | cons y L ih =>
      intro b h; simp only [List.foldlM_cons, h y (by simp)]; exact ih b fun x hx => h x (by simp [hx])
  intro L; induction L with
  | nil => intro _ h; cases h
  | cons y L ih =>
    intro init hx hnd hs
    simp only [List.foldlM_cons]
    by_cases hy : y = x0
    · subst hy
      cases hf : f init y with
      | error e => rfl
      | ok b => exact skip L b fun x hx' => hs x (by simp [hx']) (fun h => (List.nodup_cons.1 hnd).1 (h ▸ hx'))
    · rw [hs y (by simp) hy init]
      exact ih init ((List.mem_cons.1 hx).resolve_left (Ne.symm hy)) (List.nodup_cons.1 hnd).2
        fun x hx' => hs x (by simp [hx'])

end Millipede

namespace Millipede.Comp.X64

open Millipede.Mod Flat

/-- The code `CallKey.code` around a statement whose calls are all calls by signature has only
calls by signature. -/
theorem CallKey.code_sigCalls (k : CallKey) {body : Stmt} (hb : body.SigCalls)
    (hx : ∀ x ∈ k.exit, x.SigCalls) : (k.code body).SigCalls := by
  unfold CallKey.code; split <;> (repeat' split) <;>
    simp_all [foldr_seq_sigCalls' _ hx]

/-- Every call of the statement that `Mod.addFn` compiles for a member is a call by signature. -/
theorem memberStmt_sigCalls (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (name : String)
    (B : BodyAt m.ownSigs s) : (memberStmt m mem name B).SigCalls := by
  refine CallKey.code_sigCalls _ ⟨paramEntry_sigCalls .., lowerMA_sigCalls ..⟩ fun x hx => ?_
  simp only [memberKey, fnKey, List.mem_append] at hx
  rcases hx with hx | hx
  · cases h : m.memberRef mem <;> simp only [h, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, List.not_mem_nil] at hx
    exact padExit_sigCalls _ x hx
  · simp only [resultExit, padStores] at hx; split at hx
    · exact padWords_sigCalls _ _ _ _ x hx
    · cases hx

/-- A part of a module that holds no root is a member's part, whose signatures are its one member's
followed by its imports'. -/
theorem ownSigs_of_part {m : ModSrcI} (hpart : m.IsPart) (hroot : m.root = none) :
    ∃ s, m.ownSigs = s :: IfaceConv.sigs m.imports := by
  obtain ⟨src, -, hm⟩ := hpart
  simp only [ModSrcI.parts, List.mem_append, List.mem_filterMap, Option.mem_toList,
    Option.map_eq_some_iff] at hm
  rcases hm with ⟨⟨s, mem⟩, -, h⟩ | ⟨r, -, rfl⟩
  · split at h
    · cases h; exact ⟨s, rfl⟩
    · cases h
  · simp [ModSrcI.rootPart] at hroot

/-- The members of a signature list are distinct. -/
theorem FMem.all_nodup (fs : List FSig) : (FMem.all fs).Nodup :=
  (FMem.all_pairwise fs).imp fun {a b} h e => by subst e; exact Nat.lt_irrefl _ h

/-- A function name without `#` names only the callee of that very name. -/
theorem nameOf_plain {callee n : String} (h : Lin.NameOf callee n) (hn : '#' ∉ n.toList) : callee = n := by
  rcases h with rfl | ⟨t, ht⟩
  · rfl
  · exact absurd (by rw [← ht]; simp [String.toList_append]) hn

/-- Naming the functions keeps their number. -/
theorem nameL_length (fs : List Tab.Fn) (names : List (String × Nat)) : (nameL fs names).length = fs.length := by
  suffices ∀ l : List Tab.Fn, (names.foldl (fun fs (n, j) => fs.modify j fun f => { f with name := n }) l).length = l.length by
    simp [nameL, this, Tab.nameFns_length]
  induction names with
  | nil => simp
  | cons x xs ih => intro l; simp [ih]

/-- Naming a table whose last function
 is a member's gives that function the member's symbol. -/
theorem nameL_last (fs : List Tab.Fn) (f : Tab.Fn) (name : String) :
    (nameL (fs ++ [f]) [(name, fs.length)]).drop fs.length = [{ f with name := name }] := by
  simp only [nameL, Tab.nameFns, List.mapIdx_append, List.foldl_cons, List.foldl_nil]
  (apply List.ext_getElem?; intro i; simp [List.getElem?_modify, List.getElem?_drop, List.getElem?_append]; grind)

/-- The table function that `Mod.addFn` makes for member `mem` of module `m` with symbol `name`,
body `B` and hoisted statement `body`. This is data. -/
def memberFn (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (name : String) (B : BodyAt m.ownSigs s)
    (body : Tab.Stmt) : Tab.Fn :=
  let k := memberKey m mem name B
  ⟨k.name, k.fr, body, k.ret, k.words, k.n + B.body.ownData⟩

/-- Compiling a member into a table that holds the functions `fs` hoists `memberStmt` against `fs`,
which adds only import-shaped functions `more`, and then adds the member's function. -/
theorem addFn_member (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (name : String)
    (B : BodyAt m.ownSigs s) {t : Tab.FnTab} {fs : List Tab.Fn} (hg : t.Good) (hfs : t.fns.toList = fs) :
    ∃ more, (∀ f ∈ more, f.isImport = true) ∧
      (Tab.hoistS (memberStmt m mem name B) fs).2 = fs ++ more ∧
      (Mod.addFn (FRen.targets m.targetsL B.fnRen) ⟨name, m.typeConv mem⟩ (m.memberRef mem) B.body t).2.fns.toList =
        (Tab.addFn (memberFn m mem name B (Tab.hoistS (memberStmt m mem name B) fs).1) (fs ++ more)).2 ∧
      (Mod.addFn (FRen.targets m.targetsL B.fnRen) ⟨name, m.typeConv mem⟩ (m.memberRef mem) B.body t).1 =
        (Tab.addFn (memberFn m mem name B (Tab.hoistS (memberStmt m mem name B) fs).1) (fs ++ more)).1 := by
  obtain ⟨r1, r2, rg⟩ := Tab.hoistT_spec (memberStmt m mem name B) t hg
  obtain ⟨more, hmore, himp⟩ := Tab.hoistS_sigCalls _ fs (memberStmt_sigCalls m mem name B)
  rw [hfs] at r1 r2
  obtain ⟨a1, a2, -⟩ := Tab.addFnT_spec (memberFn m mem name B (Tab.hoistT (memberStmt m mem name B) t).1) _ rg
  refine ⟨more, himp, hmore, ?_, ?_⟩
  · rw [← r1, ← hmore, ← r2, ← a2]; rfl
  · rw [← r1, ← hmore, ← r2, ← a1]; rfl

/-- The table of a member part whose one named member `mem` has symbol `name` and body `B`: the
imports' callees, the functions `more` that hoisting the member's statement adds, all
import-shaped, and the member's function, unless an equal function is already there. -/
theorem table_member {m : ModSrcI} {src : Src} {tab : TableL} (F : FrontShape m src tab) {s0 : FSig}
    (hs0 : m.ownSigs = s0 :: IfaceConv.sigs m.imports) (hroot : m.root = none)
    {s : FSig} {mem : FMem s m.ownSigs} {name : String} (hname : m.own.name? mem = some name)
    {B : BodyAt m.ownSigs s} (hB : m.own.body mem = some B) :
    ∃ more, (∀ f ∈ more, f.isImport = true) ∧
      (Tab.hoistS (memberStmt m mem name B) m.importFns).2 = m.importFns ++ more ∧
      (Tab.addFn (memberFn m mem name B (Tab.hoistS (memberStmt m mem name B) m.importFns).1)
        (m.importFns ++ more)).2 = tab.funs ∧
      [(name, (Tab.addFn (memberFn m mem name B (Tab.hoistS (memberStmt m mem name B) m.importFns).1)
        (m.importFns ++ more)).1)] = tab.members := by
  have huniq : ∀ x ∈ FMem.all m.ownSigs, m.own.name? x.2 ≠ none → x = ⟨_, mem⟩ := by
    intro x _ hx
    have h1 : x.2.idx + (IfaceConv.sigs m.imports).length < m.ownSigs.length := FLib.name?_idx m.own x.2 hx
    have h2 : mem.idx + (IfaceConv.sigs m.imports).length < m.ownSigs.length :=
      FLib.name?_idx m.own mem (by simp [hname])
    have hl : m.ownSigs.length = (IfaceConv.sigs m.imports).length + 1 := by rw [hs0]; rfl
    exact FMem.eq_of_idx _ _ (by omega)
  -- the member's function is the only one that `addMembers` adds
  have hadd : ∀ st, addMembers m st =
      (addMember m mem name B st).bind
        fun r => .ok ([(name, r.1)], r.2) := by
    intro st
    have hnd : (FMem.all m.ownSigs).reverse.Nodup := List.pairwise_reverse.2 ((FMem.all_nodup _).imp Ne.symm)
    unfold addMembers
    refine (foldlM_one _ (⟨_, mem⟩ : (s : FSig) × FMem s m.ownSigs) _ _ (List.mem_reverse.2 (FMem.mem_all _)) hnd fun x hx hne b => ?_).trans ?_
    · have hn : m.own.name? x.2 = none := by
        cases hc : m.own.name? x.2 with
        | none => rfl
        | some _ => exact absurd (huniq x (List.mem_reverse.1 hx) (by simp [hc])) hne
      obtain ⟨acc, st⟩ := b; obtain ⟨s', mem'⟩ := x
      dsimp only at hn ⊢; rw [hn]; rfl
    · dsimp only; rw [hname, hB]; simp only [List.nil_append]; rfl
  have ht := F.table
  simp only [tableL] at ht
  rw [hadd] at ht
  simp only [addMember] at ht
  have hc1 : (B.body.memOk && B.body.certified) = true := by
    cases h : (B.body.memOk && B.body.certified)
    · simp [h] at ht; cases ht
    · rfl
  have hc2 : decide (REXT + s.params.length ≤ FR) = true := by
    cases h : decide (REXT + s.params.length ≤ FR)
    · simp [hc1, h] at ht; cases ht
    · rfl
  simp only [hc1, hc2, ite_true] at ht
  split at ht
  rotate_left
  · rename_i r hr; simp [hroot] at hr
  simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at ht
  have hnames : m.importFns.map (·.name) = m.imports.map (·.decl.name) := by
    simp [ModSrcI.importFns, importFn, Function.comp_def]
  have hnd : (m.imports.map (·.decl.name)).Nodup := (List.nodup_append.1 F.nodup).2.1
  obtain ⟨h0, g0⟩ := Flat.Tab.foldl_addFnT m.importFns ⟨#[], ∅⟩ (fun _ => by simp [Flat.Tab.findFn])
    (List.Pairwise.of_map (·.name) (fun _ _ h e => h (e ▸ rfl)) (hnames ▸ hnd)) (by simp)
  simp only [List.nil_append] at h0
  obtain ⟨more, himp, hmore, hfuns, hidx⟩ := addFn_member m mem name B g0 h0
  have hT := congrArg TableL.funs ht
  have hM := congrArg TableL.members ht
  dsimp only at hT hM
  rw [hfuns] at hT; rw [hidx] at hM
  exact ⟨more, himp, hmore, hT, hM⟩

/-- The imports' callees agree with the view of the body's simulation of a part with as many
imports. -/
theorem Part.viewTab_agrees {m : ModSrcI} {P : Part} (hbase : P.base = m.imports.length) :
    Lin.Agrees m.importFns (P.viewTab m) := by
  intro i e' hi
  have hil : i < m.imports.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1; simpa [ModSrcI.importFns] using this
  refine ⟨Lin.linFn e', ?_, rfl, rfl, rfl, Or.inl rfl, rfl⟩
  rw [Part.viewTab, Mod.view_get]; simp [hbase ▸ hil, hi]

/-- In a part whose one function `lfn` has a name that no import has, when no name holds `#`, a
call compiled in the view of the body's simulation calls the import of its callee's name: a call
reaches a function whose name names the callee (`Compiled.call_name`), which without `#` is the
callee's own name, so it is the import of that name or, for no import, the part's function. -/
theorem Part.impsMatch_one {m : ModSrcI} {P : Part} {imps : List Export} {lfn : Lin.Fn}
    (hlin : P.s.lin = [lfn]) (hbase : P.base = m.imports.length)
    (hpre : (P.impsPre imps).length = m.imports.length)
    (hnames : (lfn.name :: m.importFns.map (·.name)).Nodup)
    (hplain : ∀ n ∈ lfn.name :: m.importFns.map (·.name), '#' ∉ n.toList) :
    Lin.ImpsMatch (P.viewTab m) (P.calleeImps m imps) (P.impsPre imps) := by
  refine ⟨fun f pc name fr body ret args d data g hc hcall => ?_⟩
  obtain ⟨fn0, hg0, hno⟩ := Lin.Compiled.call_name hc hcall
  simp only [Imp.ofList_apply, Part.calleeImps]
  rw [Part.viewTab, Mod.view_get] at hg0
  split at hg0
  · -- an import's callee, the first of its name
    rename_i hlt
    have hfl : g < m.importFns.length := by simpa [ModSrcI.importFns, hbase] using hlt
    have hfn0 : fn0 = Lin.linFn m.importFns[g] := by
      simp [List.getElem?_eq_getElem hfl] at hg0; exact hg0.symm
    have hn := nameOf_plain hno (by
      rw [hfn0]; exact hplain _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hfl))))
    rw [hfn0] at hn; simp only [Lin.linFn] at hn; rw [hn]
    rw [find?_zip_name (·.name) m.importFns (P.impsPre imps) g _ (List.nodup_cons.1 hnames).2 (List.getElem?_eq_getElem hfl) (by omega)]
    simp [List.zip, List.getElem?_zipWith, List.getElem?_eq_getElem (by omega : g < (P.impsPre imps).length), hfl]
  · -- the part's function, whose name no import has
    rw [hlin] at hg0
    have hfn0 : fn0.name = lfn.name := by
      rcases h : g - P.base with _ | k <;> simp [h] at hg0; rw [← hg0]
    have hn := nameOf_plain hno (by rw [hfn0]; exact hplain _ List.mem_cons_self)
    rw [hfn0] at hn
    rw [List.getElem?_eq_none (by omega), List.find?_eq_none.2 fun x hx => ?_]
    · rfl
    · simp only [beq_iff_eq, hn]
      exact fun h => (List.nodup_cons.1 hnames).1 (by rw [← h]; exact List.mem_map_of_mem (List.of_mem_zip hx).1)

/-- In a member part that the build accepts, function `j` of the view of the body's simulation is
the statement `memberStmt` that `Mod.addFn` compiled for the export's member followed by `ret`,
from the own functions the front compiled, the optimised ones or the source's, and its calls of
imports call the imports of their callees' names (`Part.calleeImps`).

The front's table is the imports' callees and then the member's function, because hoisting the
member's statement adds only import-shaped callees, which the build's check refuses past the
imports, so the member's function is the part's only one. A call reaches a function whose name
names its callee (`Compiled.call_name`), and since no name holds `#` that is the function of the
callee's own name. -/
theorem memberCode_at {o : Compile.Options} {m : ModSrcI} {out : Mod.Out} {P : Part}
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} {imps : List Export}
    (hpart : m.IsPart) (hroot : m.root = none) (hB : PartBuilt o m out P) (hI : ImpsAt m P calleeSems imps)
    {e : MemberI m.ownSigs} (he : e ∈ m.exports)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) :
    ∃ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) ∧ ∃ B', own'.body e.mem = some B' ∧
      ∃ lfn : Lin.Fn, lfn.ret = (memberKey { m with own := own' } e.mem e.conv.decl.name B').ret ∧
        Lin.EntryCode (P.viewTab m) (P.base + j) lfn (memberStmt { m with own := own' } e.mem e.conv.decl.name B') ∧
        Lin.ImpsMatch (P.viewTab m) (P.calleeImps m imps) (P.impsPre imps) := by
  -- the front compiled the module with the source's own functions or the optimised ones
  obtain ⟨own', hown, hf⟩ : ∃ own' : FLib (IfaceConv.sigs m.imports) m.ownSigs, (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) ∧
      frontOf { m with own := own' } = .ok P.s := by
    obtain ⟨m', hm', hf⟩ := front_ok hB.front
    rcases hm' with rfl | rfl
    · refine ⟨_, .inl rfl, ?_⟩
      have : m.optimize (libOpt o) = { m with own := (m.optimize (libOpt o)).own } := by
        cases m; simp_all [ModSrcI.optimize]
      rw [← this]; exact hf
    · exact ⟨_, .inr rfl, hf⟩
  obtain ⟨tab, F⟩ := frontOf_shape hf
  -- the export's member is named, so it has a body, and it is the part's one named member
  have hname : own'.name? e.mem = some e.conv.decl.name := by
    have := F.membersOk e (List.mem_filter.1 he).1
    simp only [memberOk, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
  obtain ⟨B', hB'⟩ := FLib.body_of_name? own' e.mem (by simp [hname])
  obtain ⟨s0, hs0⟩ := ownSigs_of_part hpart hroot
  refine ⟨own', hown, B', hB', ?_⟩
  -- the table is the imports' callees, the callees hoisting adds and the member's function
  obtain ⟨more, himp, hmore, hT, hM⟩ := table_member F hs0 hroot hname hB'
  have hnames : m.importFns.map (·.name) = m.imports.map (·.decl.name) := by
    simp [ModSrcI.importFns, importFn, Function.comp_def]
  have hnd : (m.imports.map (·.decl.name)).Nodup := (List.nodup_append.1 F.nodup).2.1
  generalize memberStmt { m with own := own' } e.mem e.conv.decl.name B' = stmt at hmore hT hM ⊢
  generalize hbody : (Tab.hoistS stmt ({ m with own := own' } : ModSrcI).importFns).1 = body at hT hM
  generalize hmf : memberFn { m with own := own' } e.mem e.conv.decl.name B' body = mf at hT hM
  have hlen : ({ m with own := own' } : ModSrcI).importFns.length = m.imports.length := by
    simp [ModSrcI.importFns]
  -- hoisting added nothing, since the build's check leaves no import-shaped function past the imports
  have hmore0 : more = [] := by
    obtain ⟨rest, hrest⟩ : ({ m with own := own' } : ModSrcI).importFns ++ more <+: tab.funs := by
      rw [← hT]; rcases Tab.addFn_cases mf (_ ++ more) with ⟨e2, -⟩ | ⟨e2, -⟩ <;> rw [e2] <;> simp
    cases more with
    | nil => rfl
    | cons f _ =>
      have := F.noStub f (by rw [← hrest, List.append_assoc, List.drop_left' hlen]; simp)
      simp [himp f (by simp)] at this
  subst hmore0
  -- the part's one function is the member's, named by its symbol
  have htop : P.s.top = none := by
    have := hB.top; rw [hroot] at this; cases h : P.s.top <;> simp_all
  have hplen : P.passes.p.length = P.s.fns.length :=
    (PassFacts.of hB.compiled.run.passes).lengths.2.2.1.trans (Src.lin_length_none htop)
  have hbase : P.base = m.imports.length := hB.compiled.run.base.trans (by rw [F.imports]; simp)
  have hfns : P.s.fns = [{ mf with name := e.conv.decl.name }] := by
    rcases Tab.addFn_cases mf (_ ++ []) with ⟨e2, -⟩ | ⟨e2, e1⟩
    · -- an equal function already in the table would leave the part no function
      rw [e2, List.append_nil] at hT
      have h0 : P.passes.p.length = 0 := by rw [hplen, F.fns, ← hT, List.length_drop, nameL_length, hlen]; simp
      simp [h0] at hj
    · rw [e2, List.append_nil] at hT; rw [e1, List.append_nil] at hM
      have := nameL_last ({ m with own := own' } : ModSrcI).importFns mf e.conv.decl.name
      rw [F.fns, ← hT, ← hM]; show List.drop m.imports.length _ = _; rw [← hlen]; exact this
  have hj0 : j = 0 := by
    have := (List.getElem?_eq_some_iff.1 hj).1; rw [hplen, hfns] at this; simpa using this
  subst hj0
  have hlin : P.s.lin = [Lin.linFn { mf with name := e.conv.decl.name }] := by simp [Src.lin, htop, hfns]
  have hg : (P.viewTab m).funs[P.base + 0]? = some (Lin.linFn { mf with name := e.conv.decl.name }) := by
    rw [Part.viewTab, view_own (Nat.le_add_right _ _), hlin]; simp
  -- the member's symbol and the imports' names hold no `#`, and they differ
  have hown : e.conv.decl.name ∈ ({ m with own := own' } : ModSrcI).ownNames :=
    List.mem_filterMap.2 ⟨⟨_, e.mem⟩, FMem.mem_all _, hname⟩
  have hout : e.conv.decl.name ∉ m.importFns.map (·.name) := by
    rw [hnames]; intro hin; exact (List.nodup_append.1 F.nodup).2.2 _ hown _ hin rfl
  have hpre : (P.impsPre imps).length = m.imports.length := by
    have := congrArg List.length hI.names
    simp only [List.length_map] at this
    simp [Part.impsPre, impsBefore, this, ← hbase]
  refine ⟨Lin.linFn { mf with name := e.conv.decl.name }, by rw [← hmf]; rfl,
    Lin.entryCode_of hg (Part.viewTab_agrees hbase) (by rw [List.append_nil] at hmore; exact hmore)
      (by rw [← hmf, ← hbody]; rfl),
    Part.impsMatch_one hlin hbase hpre (List.nodup_cons.2 ⟨hout, hnames ▸ hnd⟩) fun n hn => ?_⟩
  rcases List.mem_cons.1 hn with rfl | hn
  · exact F.noHash _ (List.mem_append_left _ hown)
  · exact F.noHash _ (List.mem_append_right _ (hnames ▸ hn))

/-- `MemberFlat.Statement` follows from the open Flat run of the member's code
(`MemberRun.Statement`), because that code is `memberStmt` followed by `ret` (`memberCode_at`). -/
theorem memberFlat_of_run {o : Compile.Options} (hrun : MemberRun.Statement o) : MemberFlat.Statement o := by
  intro m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
  obtain ⟨own', hown, B', hB', lfn, hret, E, hM⟩ := memberCode_at hpart hroot hB hI he hj
  refine ⟨_, lfn, _, E, hM, ?_⟩
  rw [hret]
  exact hrun m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn own' hown B' hB'

end Millipede.Comp.X64
