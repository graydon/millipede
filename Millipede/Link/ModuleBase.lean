module

public import Millipede.Link.ModuleFacts

@[expose] public section

/-!
# The region bases of an open run

The base check of a module's compile gives each reached position of an own function a list of
base facts, each saying that a slot holds the function's region base plus an offset. Along an open
run of an export the facts hold at every activation, the running one and each suspended one, each
with its own region base, and each such base lies with its function's memory need inside the
export's memory need from the export's base. A call of an import therefore passes a region base
whose memory need lies inside the export's, which is what `Part.PassesBaseM` asks.
-/

namespace Millipede.Mod

open Lin (Instr State Act)
open Flat (Operand Frame)
open Millipede.Comp.X64

/-- Every fact of `fs` holds of frame `f` with region base `bs` (proof-only). -/
def BFacts.Holds (bs : UInt64) (f : Frame) (fs : BFacts) : Prop :=
  ∀ x c, (x, c) ∈ fs → f x = bs + UInt64.ofNat c

/-- The position has facts, and they hold (proof-only). -/
def BFacts.HoldsO (bs : UInt64) (f : Frame) (t : Option BFacts) : Prop :=
  ∃ fs, t = some fs ∧ BFacts.Holds bs f fs

/-- A region base `bs` whose memory need `m` lies inside the `M` bytes from `b` (proof-only). -/
def InBase (b : UInt64) (M : Nat) (bs : UInt64) (m : Nat) : Prop :=
  b.toNat ≤ bs.toNat ∧ bs.toNat + m ≤ b.toNat + M

theorem BFacts.sub_holds {t : Option BFacts} {fs : BFacts} {bs : UInt64} {f : Frame}
    (h : BFacts.sub t fs = true) (hh : BFacts.Holds bs f fs) : BFacts.HoldsO bs f t := by
  cases t with
  | none => cases h
  | some ts =>
    refine ⟨ts, rfl, fun x c hx => hh x c ?_⟩
    simp only [BFacts.sub, List.all_eq_true] at h
    simpa using h _ hx

theorem BFacts.holds_filter {bs : UInt64} {f : Frame} {fs : BFacts} {q : Nat × Nat → Bool}
    (h : BFacts.Holds bs f fs) : BFacts.Holds bs f (fs.filter q) :=
  fun x c hx => h x c (List.mem_filter.1 hx).1

theorem BFacts.holds_writes {bs : UInt64} {f : Frame} {fs : BFacts} {d : Nat} {vs : List UInt64}
    (h : BFacts.Holds bs f fs) (hout : ∀ x c, (x, c) ∈ fs → x < d ∨ d + vs.length ≤ x) :
    BFacts.Holds bs (f.writes d vs) fs := fun x c hx => by
  rw [Flat.Frame.writes_out _ _ _ _ (hout x c hx)]; exact h x c hx

theorem BFacts.holds_kill {bs : UInt64} {f : Frame} {fs : BFacts} (x : Nat) (v : UInt64)
    (h : BFacts.Holds bs f fs) : BFacts.Holds bs (f.set x v) (fs.kill x) := fun y c hy => by
  simp only [BFacts.kill, List.mem_filter, bne_iff_ne, ne_eq] at hy
  rw [Flat.Frame.set_ne _ _ hy.2]; exact h y c hy.1

theorem BFacts.mem_offs {fs : BFacts} {y c : Nat} (h : c ∈ fs.offs y) : (y, c) ∈ fs := by
  simp only [BFacts.offs, List.mem_filterMap] at h
  obtain ⟨⟨z, c'⟩, hm, he⟩ := h
  split at he
  · cases he; rename_i hz; subst hz; exact hm
  · cases he

/-- The facts after an instruction other than a call, a jump or `ret` hold of the frame it
leaves, when the region base of an entry function is the data region's address. -/
theorem BFacts.holds_next {κ : CostModel} {D : UInt64} {ω : Oracle} {fn : Lin.Fn} {ins : Instr}
    {s s' : State} (mi : Nat) (top : Bool) {bs : UInt64} {fs : BFacts}
    (hj : ∀ l, ins ≠ .jmp l) (hz : ∀ c l, ins ≠ .jz c l) (hc : ∀ cs l, ins ≠ .jcmp cs l)
    (hcall : ∀ g a d, ins ≠ .call g a d) (hr : ins ≠ .ret) (htop : top = true → bs = D)
    (h : Lin.exec κ D ω fn ins s = some s') (hh : BFacts.Holds bs s.frame fs) :
    s'.fn = s.fn ∧ s'.pc = s.pc + 1 ∧ s'.stack = s.stack ∧
      BFacts.Holds bs s'.frame (BFacts.next mi top fs ins) := by
  cases ins with
  | jmp l => exact absurd rfl (hj l)
  | jz c l => exact absurd rfl (hz c l)
  | jcmp cs l => exact absurd rfl (hc cs l)
  | call g a d => exact absurd rfl (hcall g a d)
  | ret => exact absurd rfl hr
  | mov x a =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, ?_⟩
    cases a with
    | slot y =>
      intro z c hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨c', hc', he⟩ := List.mem_map.1 hz
        cases he
        simp only [Flat.Frame.set_same, Operand.eval]
        exact hh y c (BFacts.mem_offs hc')
      · exact BFacts.holds_kill x _ hh z c hz
    | imm _ => exact BFacts.holds_kill x _ hh
  | bin op x a b =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, ?_⟩
    have hk := BFacts.holds_kill x (op.eval (a.eval s.frame) (b.eval s.frame)) hh
    cases op <;> try exact hk
    cases a with
    | imm _ => exact hk
    | slot y =>
      cases b with
      | slot _ => exact hk
      | imm n =>
        intro z c hz
        rcases List.mem_append.1 hz with hz | hz
        · obtain ⟨c', hc', he⟩ := List.mem_map.1 hz
          cases he
          simp only [Flat.Frame.set_same, Operand.eval, Flat.BinOp.eval]
          rw [hh y c' (BFacts.mem_offs (List.mem_filter.1 hc').1)]
          simp only [UInt64.ofNat_add, UInt64.ofNat_toNat]
          ac_rfl
        · exact hk z c hz
  | load w x a off =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, BFacts.holds_kill x _ hh⟩
  | store w a off b =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, hh⟩
  | ext sym nr x args c =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, BFacts.holds_kill x _ hh⟩
  | tick t =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, hh⟩
  | base x =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, ?_⟩
    cases top with
    | false => exact BFacts.holds_kill x _ hh
    | true =>
      intro z c hz
      rcases List.mem_cons.1 hz with hz | hz
      · cases hz; simp [htop rfl]
      · exact BFacts.holds_kill x _ hh z c hz

/-- The value of the argument that `argAt` checks is the slot's value. -/
theorem BFacts.argAt_val {fs : BFacts} {args : List Operand} {x c : Nat} {f : Frame} {bs : UInt64}
    (h : BFacts.argAt fs args x c = true) (hh : BFacts.Holds bs f fs) :
    (args.map (Operand.eval f)).getD x 0 = bs + UInt64.ofNat c := by
  unfold BFacts.argAt at h
  split at h
  · rename_i y hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]
    exact hh y c (by simpa using h)
  · cases h

namespace BaseView

variable (B : BaseView)

/-- The suspended activations of an open run, below a running function `g`: each is an own
function whose facts at its return position hold, with its own region base inside the export's
memory need, which is the run's base `b` for the entry function, once the words `g` returns are
written (proof-only). -/
def StackOk (b : UInt64) (M : Nat) : Nat → List Act → Prop
  | _, [] => True
  | g, a :: st => B.base ≤ a.fn ∧ (∃ ba, InBase b M ba (B.mem a.fn) ∧ (B.top = some a.fn → ba = b) ∧
      ∀ vs : List UInt64, vs.length = B.rl g →
        BFacts.HoldsO ba (a.frame.writes a.dst vs) (B.facts a.fn a.pc)) ∧ StackOk b M a.fn st

/-- The invariant of an open run with region base `b` and memory need `M`: the running function is
an own function whose facts hold with a region base inside the memory need, which is `b` for the
entry function, and so are the suspended activations (proof-only). -/
def Inv (b : UInt64) (M : Nat) (s : State) : Prop :=
  B.base ≤ s.fn ∧ (∃ bs, InBase b M bs (B.mem s.fn) ∧ (B.top = some s.fn → bs = b) ∧
    BFacts.HoldsO bs s.frame (B.facts s.fn s.pc)) ∧ B.StackOk b M s.fn s.stack

/-- What the base check gives of a view: each own function passes `fnOk`, and `rl` gives the
returned words of each own function (proof-only). -/
structure Fits (V : Lin.Prog) : Prop where
  own : ∀ i fn, V.funs[i]? = some fn → B.base ≤ i → B.fnOk i fn = true
  rl : ∀ g fn, V.funs[g]? = some fn → B.base ≤ g → B.rl g = fn.ret.length

theorem fnOk_at {i : Nat} {fn : Lin.Fn} (h : B.fnOk i fn = true) {pc : Nat} {ins : Instr}
    (hi : fn.code[pc]? = some ins) {fs : BFacts} (hf : B.facts i pc = some fs) :
    B.insOk i pc fs ins = true := by
  simp only [fnOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 (ins, pc) (List.mem_zipIdx_iff_getElem?.2 hi)
  simpa [hf] using this

/-- The offset `c` that a call's check picks puts the callee's region base inside the caller's
memory need. -/
theorem inBase_off {b bs : UInt64} {M mi mg c : Nat} (hbM : b.toNat + M < 2 ^ 64)
    (hin : InBase b M bs mi) (hc : c + mg ≤ mi) :
    (bs + UInt64.ofNat c).toNat = bs.toNat + c ∧ InBase b M (bs + UInt64.ofNat c) mg := by
  have hlt : bs.toNat + c < 2 ^ 64 := by unfold InBase at hin; omega
  have he : (bs + UInt64.ofNat c).toNat = bs.toNat + c := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := c) (by omega),
      Nat.mod_eq_of_lt hlt]
  refine ⟨he, ?_⟩
  unfold InBase at hin ⊢; rw [he]; omega

/-- Every import of `I`, called in a running world, returns the number of words that `rl` records
for it (proof-only). -/
def ImpsRet (I : List Imp) : Prop :=
  ∀ g im, I[g]? = some im → ∀ ω D vs h w, w.halted = false → (im.mean ω D vs h w).rets.length = B.rl g

/-- One step of the open semantics keeps the invariant, when each import returns its recorded
number of words and a view with an entry function runs with the data region's address as its
base. -/
theorem step_inv {κ : CostModel} {D : UInt64} {V : Lin.Prog} {I : List Imp} (F : B.Fits V)
    (hI : I.length = B.base) (hIr : B.ImpsRet I) {b : UInt64} {M : Nat} (hbM : b.toNat + M < 2 ^ 64)
    (hD : B.top.isSome → b = D) {ω : Oracle}
    {s s' : State} (h : ostep κ D V I ω s = some s') (hs : B.Inv b M s) : B.Inv b M s' := by
  obtain ⟨hbase, ⟨bs, hin, htb, fs, hfs, hh⟩, hst⟩ := hs
  unfold ostep at h
  split at h
  · cases h; exact ⟨hbase, ⟨bs, hin, htb, fs, hfs, hh⟩, hst⟩
  rename_i hrun
  split at h
  · -- a call of an import
    rename_i im args d himp
    cases h
    obtain ⟨fn, g, hf, hc, hIg⟩ := impAt_eq_some.1 himp
    have hg : g < B.base := hI ▸ (List.getElem?_eq_some_iff.1 hIg).1
    have hok := B.fnOk_at (F.own _ _ hf hbase) hc hfs
    simp only [insOk, callOk, hg, ite_true, Bool.and_eq_true] at hok
    refine ⟨hbase, ⟨bs, hin, htb, BFacts.sub_holds hok.2 ?_⟩, hst⟩
    refine BFacts.holds_writes (BFacts.holds_filter hh) fun x c hx => ?_
    simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hx
    rw [hIr g im hIg ω D _ _ _ (by simpa using hrun)]
    exact hx.2
  rename_i hnimp
  unfold Lin.step at h
  split at h
  · cases h; exact ⟨hbase, ⟨bs, hin, htb, fs, hfs, hh⟩, hst⟩
  split at h
  · cases h
  rename_i fn hf
  split at h
  · cases h
  rename_i ins hins
  split at h
  rotate_left
  · cases h
  have hok := B.fnOk_at (F.own _ _ hf hbase) hins hfs
  cases ins with
  | jmp l =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    simp only [insOk] at hok
    exact ⟨hbase, ⟨bs, hin, htb, BFacts.sub_holds hok hh⟩, hst⟩
  | jz c l =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    simp only [insOk, Bool.and_eq_true] at hok
    refine ⟨hbase, ⟨bs, hin, htb, ?_⟩, hst⟩
    split
    · exact BFacts.sub_holds hok.1 hh
    · exact BFacts.sub_holds hok.2 hh
  | jcmp cs l =>
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    simp only [insOk, Bool.and_eq_true] at hok
    refine ⟨hbase, ⟨bs, hin, htb, ?_⟩, hst⟩
    split
    · exact BFacts.sub_holds hok.2 hh
    · exact BFacts.sub_holds hok.1 hh
  | ret =>
    simp only [Lin.exec] at h
    split at h
    · cases h
    rename_i a st hstk
    simp only [Option.some.injEq] at h; subst h
    rw [hstk] at hst
    obtain ⟨hab, ⟨ba, hina, htba, hret⟩, hst'⟩ := hst
    exact ⟨hab, ⟨ba, hina, htba, hret _ (by rw [F.rl _ _ hf hbase]; simp)⟩, hst'⟩
  | call g args d =>
    have hg : B.base ≤ g := by
      rcases Nat.lt_or_ge g B.base with hlt | hge
      · exfalso
        obtain ⟨im, him⟩ : ∃ im, I[g]? = some im := ⟨I[g], by simp [hI, hlt]⟩
        exact absurd (impAt_eq_some (I := I).2 ⟨fn, g, hf, hins, him⟩) (by rw [hnimp]; simp)
      · exact hge
    simp only [Lin.exec, Option.some.injEq] at h; subst h
    simp only [insOk, callOk, Nat.not_lt.2 hg, ite_false] at hok
    split at hok
    · cases hok
    rename_i e he
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨⟨htg, c, -, hcm, hargs⟩, hnext⟩ := hok
    obtain ⟨-, hin'⟩ := inBase_off hbM hin hcm
    refine ⟨hg, ⟨bs + UInt64.ofNat c, hin', fun h' => absurd h' (by simpa using htg), e, he,
      fun x c0 hx => ?_⟩, ⟨hbase, ⟨bs, hin, htb, fun vs hvs => BFacts.sub_holds hnext ?_⟩, hst⟩⟩
    · have := BFacts.argAt_val (hargs (x, c0) hx) hh
      simp only [Flat.Frame.ofList]
      rw [this, UInt64.ofNat_add]; ac_rfl
    · refine BFacts.holds_writes (BFacts.holds_filter hh) fun x c hx => ?_
      simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hx
      simp only at hvs
      show x < d ∨ d + vs.length ≤ x
      omega
  | _ =>
    obtain ⟨h1, h2, h3, h4⟩ := BFacts.holds_next (B.mem s.fn) (B.top == some s.fn) (by simp)
      (by simp) (by simp) (by simp) (by simp)
      (fun ht => (htb (by simpa using ht)).trans (hD (by simp [beq_iff_eq.1 ht]))) h hh
    simp only [insOk] at hok
    refine ⟨h1 ▸ hbase, ⟨bs, h1 ▸ hin, h1 ▸ htb, ?_⟩, h1 ▸ h3 ▸ hst⟩
    rw [h1, h2]; exact BFacts.sub_holds hok h4

/-- A run keeps an invariant that each step keeps. -/
theorem _root_.Millipede.Sem.run_inv (S : Sem) (ω : Oracle) (Q : S.State → Prop)
    (hQ : ∀ s s', S.step ω s = some s' → Q s → Q s') :
    ∀ (n : Nat) (s x : S.State), S.run ω s n = some x → Q s → Q x
  | 0, _, _, h, hs => by cases h; exact hs
  | n + 1, s, x, h, hs => by
    rw [Sem.run_succ] at h
    cases hst : S.step ω s with
    | none => simp [hst] at h
    | some s₁ =>
      simp only [hst, Option.bind_some] at h
      exact Sem.run_inv S ω Q hQ n s₁ x h (hQ s s₁ hst hs)

/-- Every call of an import in a reached state of an open run that keeps the invariant passes,
in each location that `impBase` names, a region base whose memory need lies inside the export's,
and the import's memory need is at most the export's. -/
theorem call_imp {V : Lin.Prog} (F : B.Fits V) {b : UInt64} {M : Nat} (hbM : b.toNat + M < 2 ^ 64)
    {x : State} (hx : B.Inv b M x) {fn : Lin.Fn} {g : Nat} {args : List Operand} {d : Nat}
    (hf : V.funs[x.fn]? = some fn) (hc : fn.code[x.pc]? = some (.call g args d)) (hg : g < B.base) :
    B.mem g ≤ M ∧ ∀ L ∈ B.impBase g,
      b.toNat ≤ ((args.map (Operand.eval x.frame)).getD L 0).toNat ∧
        ((args.map (Operand.eval x.frame)).getD L 0).toNat + B.mem g ≤ b.toNat + M := by
  obtain ⟨hbase, ⟨bs, hin, -, fs, hfs, hh⟩, -⟩ := hx
  have hok := B.fnOk_at (F.own _ _ hf hbase) hc hfs
  simp only [insOk, callOk, hg, ite_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨c, -, hcm, hargs⟩, -⟩ := hok
  obtain ⟨he, hin'⟩ := inBase_off hbM hin hcm
  refine ⟨by unfold InBase at hin hin'; omega, fun L hL => ?_⟩
  rw [BFacts.argAt_val (hargs L hL) hh]
  unfold InBase at hin'
  omega

end BaseView

end Millipede.Mod

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Every call of an import in an open run of an export of compiled module `P`, entered with the
export's region base `b` in the location of its last argument word when that location is live,
with any meanings `I` of the imports that return their signatures' numbers of words, gives the
import a region base whose memory need lies within the export's memory need from
`b` (a proof-only property of the module's code). The callee's memory need is at most the
export's, and every location that holds the callee's base slot at its entry is passed a word in
that range. -/
def Part.PassesBaseM (P : Part) : Prop :=
  ∀ (I : List Imp), I.length = P.base →
    (∀ (g : Nat) (sg : Mod.Sig) (im : Imp), P.out.imports[g]? = some sg → I[g]? = some im →
      ∀ ω D vs h (w : World), w.halted = false → (im.mean ω D vs h w).rets.length = sg.rets) →
    ∀ j fn, P.ps.p[j]? = some fn → ∀ ω (b : UInt64) fr h w n x,
    (P.k + Compile.x64Args.getD (P.ar j - 1) 0 ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
      fr (P.k + Compile.x64Args.getD (P.ar j - 1) 0) = b) → b.toNat + P.memAt j < 2 ^ 64 →
    (osem Millipede.X64.κ b (P.viewM (P.memAt j)) I).run ω (linEntry (P.base + j) fr h w) n = some x →
    ∀ fn' g' args d sg, (P.viewM (P.memAt j)).funs[x.fn]? = some fn' →
      fn'.code[x.pc]? = some (.call g' args d) → P.out.imports[g']? = some sg →
      sg.memNeed ≤ P.memAt j ∧ ∀ L, (Flat.BP, L) ∈ sg.entry →
        b.toNat ≤ ((args.map (Flat.Operand.eval x.frame)).getD L 0).toNat ∧
          ((args.map (Flat.Operand.eval x.frame)).getD L 0).toNat + sg.memNeed ≤ b.toNat + P.memAt j

/-- Every call of an import in an open run of an export of compiled module `P` with the imports
`imps`, entered with the export's region base `b` in its base location when that location is
live, gives the import a region base whose memory need lies within the export's memory need from
`b`. -/
def Part.PassesBase (P : Part) (imps : List Export) : Prop :=
  ∀ j fn, P.ps.p[j]? = some fn → ∀ ω (b : UInt64) fr h w n x,
    (P.k + Compile.x64Args.getD (P.ar j - 1) 0 ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
      fr (P.k + Compile.x64Args.getD (P.ar j - 1) 0) = b) → b.toNat + P.memAt j < 2 ^ 64 →
    (osem Millipede.X64.κ b (P.viewM (P.memAt j)) (imps.map (Export.imp P.k))).run ω
      (linEntry (P.base + j) fr h w) n = some x →
    ∀ fn' g' args d e, (P.viewM (P.memAt j)).funs[x.fn]? = some fn' →
      fn'.code[x.pc]? = some (.call g' args d) → imps[g']? = some e →
      e.InRegion b (P.memAt j)
        (e.sig.baseOfArgs b (argWords P.k e.sig b (args.map (Flat.Operand.eval x.frame))))

/-- Imports that can stand for a compiled module's signatures return their signatures' numbers of
words, because each returns its export's number and the export carries the signature's. -/
theorem Part.impsRet {P : Part} {imps : List Export}
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) :
    ∀ (g : Nat) (sg : Mod.Sig) (im : Imp), P.out.imports[g]? = some sg →
      (imps.map (Export.imp P.k))[g]? = some im →
      ∀ ω D vs h (w : World), w.halted = false → (im.mean ω D vs h w).rets.length = sg.rets := by
  intro g sg im hsg' him ω D vs h w hw
  obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp P.k = im := by
    simpa [List.getElem?_map] using him
  obtain ⟨sg', hsg'', -, hrets⟩ := (hshape g e he).sig
  rw [hsg'] at hsg''; cases hsg''
  rw [← hrets]
  exact (hshape g e he).retsLen ω _ _ h w (argWords_length _ _ _ _) hw

/-- A call of an import that can stand for signature `sg` of a compiled module passes a region inside
the `M` bytes from `b`, when the signature's memory need is at most `M` and each location that
holds the base slot at the signature's entry is passed a base whose memory need lies there. An
import that reads its base reads it from such a location, and one that does not is given the
caller's base `b`. -/
theorem Part.inRegion_of {P : Part} {g : Nat} {e : Export}
    (hsh : ImpShape P.k (Compile.x64C P.o) P.out g e) {sg : Mod.Sig}
    (hsg : P.out.imports[g]? = some sg) {b : UInt64} {M : Nat} {ws : List UInt64}
    (hmem : sg.memNeed ≤ M)
    (hloc : ∀ L, (Flat.BP, L) ∈ sg.entry →
      b.toNat ≤ (ws.getD L 0).toNat ∧ (ws.getD L 0).toNat + sg.memNeed ≤ b.toNat + M) :
    e.InRegion b M (e.sig.baseOfArgs b (argWords P.k e.sig b ws)) := by
  have hm := hsh.memNeed sg hsg
  have hlt : e.sig.args - 1 < (argWords P.k e.sig b ws).length := by
    rw [argWords_length]; have := hsh.pos; omega
  simp only [Sig.baseOfArgs, hsh.base, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some, argWords_getElem hlt]
  split
  · rename_i hr
    have := hloc _ (hsh.baseAt sg hsg hr)
    rw [List.getD_eq_getElem?_getD] at this
    unfold Export.InRegion; rw [hm]; exact this
  · unfold Export.InRegion; rw [hm]; omega

/-- A compiled module whose code passes region bases as `PassesBaseM` states passes them as its
imports' contracts ask, for imports that can stand for its signatures. -/
theorem Part.passesBase_of {P : Part} (G : P.PassesBaseM) {imps : List Export}
    (hI : imps.length = P.base) (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) :
    P.PassesBase imps := by
  intro j fn hj ω b fr h w n x hfr hb hrun fn' g' args d e hf hc he
  have hsh := hshape g' e he
  obtain ⟨sg, hsg, -, -⟩ := hsh.sig
  obtain ⟨hmem, hloc⟩ := G _ (by simp [hI]) (Part.impsRet hshape) j fn hj ω b fr h w n x hfr hb
    hrun fn' g' args d sg hf hc hsg
  exact Part.inRegion_of hsh hsg hmem hloc

/-- The memory need of a compiled module's own function is the one its source gives. -/
theorem Part.memAt_eq {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) {j : Nat}
    {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn) : P.memAt j = P.s.mems.getD j 0 := by
  have F := PassFacts.of M.passes
  obtain ⟨-, hq, hp, -, -⟩ := F.lengths
  have hlt := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨fo, ho⟩ : ∃ fo, P.s.lin[j]? = some fo := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨fq, hfq⟩ : ∃ fq, P.ps.q[j]? = some fq := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  simp only [Part.memAt, M.exports, expsOf, List.getElem?_map, List.getElem?_zipIdx, List.zip,
    List.getElem?_zipWith, ho, hfq, hj, Option.map_some, Option.getD_some]
  simp

/-- The view that the base check of a compiled module reads. -/
abbrev Part.baseView (P : Part) : BaseView :=
  baseViewOf (P.out.imports.toArray[·]?) P.base (P.s.topAt P.base) (P.s.baseMems P.out.imports)
    P.ps.p P.ps.maps P.ps.lv

/-- Without the entry function, the memory needs the base check reads are those of the source. -/
theorem Src.baseMems_none {s : Src} (ht : s.top = none) (imps : List Mod.Sig) :
    s.baseMems imps = s.mems := by
  simp [Src.baseMems, Src.mems, ht]

/-- The base check records the number of words of an import's signature as the words the import
returns. -/
theorem Part.baseView_rl_imp {P : Part} {g : Nat} {sg : Mod.Sig}
    (hsg : P.out.imports[g]? = some sg) : P.baseView.rl g = sg.rets := by
  have hg : g < P.base := (List.getElem?_eq_some_iff.1 hsg).1
  change Lin.natAt (viewP P.out P.ps).retLens g = _
  rw [RegAlloc.natAt_retLens_eq]
  simp only [RegAlloc.retLen, viewP, view]
  rw [List.getElem?_append_left (by simpa using hg), List.getElem?_map, List.getElem?_range hg]
  simp [stubAt, hsg, stubOf]

/-- Imports that return their signatures' numbers of words return the numbers the base check
records. -/
theorem Part.baseView_impsRet {P : Part} {I : List Imp} (hI : I.length = P.base)
    (hIr : ∀ (g : Nat) (sg : Mod.Sig) (im : Imp), P.out.imports[g]? = some sg → I[g]? = some im →
      ∀ ω D vs h (w : World), w.halted = false → (im.mean ω D vs h w).rets.length = sg.rets) :
    P.baseView.ImpsRet I := fun g im him ω D vs h w hw => by
  obtain ⟨sg', hsg'⟩ : ∃ sg', P.out.imports[g]? = some sg' :=
    ⟨_, List.getElem?_eq_getElem (by
      have := hI; simp only [Part.base] at this; rw [← this]; exact (List.getElem?_eq_some_iff.1 him).1)⟩
  rw [hIr g sg' im hsg' him ω D vs h w hw, Part.baseView_rl_imp hsg']

/-- A compiled module without the entry function passes the base check in its view with any data
region. -/
theorem Part.baseFits {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) (mm : Nat) : P.baseView.Fits (P.viewM mm) where
  own i fn hf hi := by
    have hok := M.baseOk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hj : P.ps.p[j]? = some fn := by rw [← viewP_own]; exact hf
    simp only [BaseView.ok, List.all_eq_true] at hok
    exact hok (fn, P.base + j) (List.mem_zipIdx_iff_le_and_getElem?_sub.2
      ⟨Nat.le_add_right _ _, by
        show P.ps.p[P.base + j - P.base]? = some fn
        rw [Nat.add_sub_cancel_left]; exact hj⟩)
  rl g fn hf _ := by
    change Lin.natAt (viewP P.out P.ps).retLens g = _
    rw [RegAlloc.natAt_retLens_eq]
    simp only [RegAlloc.retLen]
    change ((viewP P.out P.ps).funs[g]?.map _).getD 0 = _
    change (viewP P.out P.ps).funs[g]? = some fn at hf
    rw [hf]; rfl

/-- The entry of an open run of a compiled module's own function `j`, with its region base `b` in
the location of its last argument word when that location is live, meets the base invariant, when
a live location holds the base slot at the entry exactly when it is that location. The entry's
facts name only live locations, so a dead base location may hold any word. -/
theorem Part.baseInv_entry {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps)
    (ht : P.s.top = none)
    (hbase : ∀ j x, x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
      ((Flat.BP, x) ∈ RegAlloc.mapOf P.ps.maps (P.base + j) 0 ↔
        x = P.k + Compile.x64Args.getD (P.ar j - 1) 0))
    {j : Nat} {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn) {b : UInt64} {fr : Flat.Frame}
    (hfr : P.k + Compile.x64Args.getD (P.ar j - 1) 0 ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
      fr (P.k + Compile.x64Args.getD (P.ar j - 1) 0) = b) (h : Flat.Heap) (w : World) :
    P.baseView.Inv b (P.memAt j) (linEntry (P.base + j) fr h w) := by
  have hok := (Part.baseFits M 0).own (P.base + j) fn
    ((viewP_own P.out P.ps j).trans hj) (Nat.le_add_right _ _)
  simp only [BaseView.fnOk, Bool.and_eq_true] at hok
  have hmem : P.baseView.mem (P.base + j) = P.memAt j := by
    rw [Part.memAt_eq M hj, ← Src.baseMems_none ht P.out.imports]
    show (if P.base + j < P.base then _ else _) = _
    simp only [Nat.add_sub_cancel_left]
    split
    · omega
    · rfl
  refine ⟨Nat.le_add_right _ _, ⟨b, by simp only [linEntry, hmem, InBase]; omega,
    fun _ => rfl, ?_⟩, trivial⟩
  have htop : P.s.topAt P.base = none := by simp [Src.topAt, ht]
  simp only [linEntry]
  split at hok
  · rename_i e he
    refine ⟨e, he, fun x c hx => ?_⟩
    have := (List.all_eq_true.1 hok.1) (x, c) hx
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, baseViewOf, htop] at this
    simp only [reduceCtorEq, ↓reduceIte, List.mem_filterMap, Prod.exists, Option.ite_none_right_eq_some,
      Option.some.injEq] at this
    obtain ⟨rfl, _, y, hm, ⟨rfl, hl⟩, rfl⟩ := this
    have hy := (hbase j y hl).1 hm
    rw [hy, hfr (hy ▸ hl)]; simp
  · cases hok.1

/-- A compiled module without the entry function passes region bases as `PassesBaseM` states,
when a live location holds the base slot at an export's entry exactly when it is the location of
the export's last argument word. -/
theorem Part.passesBaseM {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps)
    (ht : P.s.top = none)
    (hbase : ∀ j x, x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
      ((Flat.BP, x) ∈ RegAlloc.mapOf P.ps.maps (P.base + j) 0 ↔
        x = P.k + Compile.x64Args.getD (P.ar j - 1) 0)) : P.PassesBaseM := by
  intro I hI hIr j fn hj ω b fr h w n x hfr hb hrun fn' g' args d sg hf hc hsg
  have F := Part.baseFits M (P.memAt j)
  have hIr' := Part.baseView_impsRet hI hIr
  have hg : g' < P.base := (List.getElem?_eq_some_iff.1 hsg).1
  have hinv := Sem.run_inv _ ω (P.baseView.Inv b (P.memAt j))
    (fun _ _ hs => P.baseView.step_inv F hI hIr' hb (fun _ => rfl) hs) n _ x hrun (Part.baseInv_entry M ht hbase hj hfr h w)
  obtain ⟨hm, hL⟩ := P.baseView.call_imp F hb hinv hf hc hg
  have hmg : P.baseView.mem g' = sg.memNeed := by
    simp only [baseViewOf, hg, ite_true, List.getElem?_toArray, hsg, Option.map_some,
      Option.getD_some]
  rw [hmg] at hm hL
  refine ⟨hm, fun L hBL => hL L ?_⟩
  simp only [baseViewOf, List.getElem?_toArray, hsg, List.mem_filterMap]
  exact ⟨(Flat.BP, L), hBL, by simp⟩


/-- The memory need that the base check gives the entry function of a compiled module that holds
it: the data region's size that the entry's form gives with the memory needs of the module's
imports and of its own functions. -/
abbrev Part.topMem (P : Part) : Nat := P.baseView.mem (P.base + P.s.fns.length)

/-- Every call of an import in an open run of the entry function of a compiled module, with its
data region at `D`, passes a region inside the entry's memory need from `D`, for imports that can
stand for the module's signatures. The entry function reads its region base with `base`, which
the open semantics answers with `D`, and the base check follows that base through the run. -/
theorem Part.entryInRegion {T : Part} (M : ModRun (x64Tgt T.o) T.o T.s T.out T.ps)
    (ht : T.s.top.isSome = true) {imps : List Export} (hI : imps.length = T.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e)
    {D : UInt64} (hD : D.toNat + T.topMem < 2 ^ 64) (mm : Nat) {ω : Oracle} {f : Flat.Frame}
    {h : Flat.Heap} {w : World} {n : Nat} {x : Lin.State}
    (hrun : (osem Millipede.X64.κ D (T.viewM mm) (imps.map (Export.imp T.k))).run ω
      (linEntry (T.base + T.s.fns.length) f h w) n = some x)
    {fn' : Lin.Fn} {g' : Nat} {args : List Flat.Operand} {d : Nat} {e : Export}
    (hf : (T.viewM mm).funs[x.fn]? = some fn') (hc : fn'.code[x.pc]? = some (.call g' args d))
    (he : imps[g']? = some e) :
    e.InRegion D T.topMem
      (e.sig.baseOfArgs D (argWords T.k e.sig D (args.map (Flat.Operand.eval x.frame)))) := by
  have F := Part.baseFits M mm
  have hI' : (imps.map (Export.imp T.k)).length = T.baseView.base := by simpa [baseViewOf] using hI
  have hIr' := Part.baseView_impsRet (by simp [hI]) (Part.impsRet hshape)
  -- the entry function and its facts at entry
  have hlen := (PassFacts.of M.passes).lengths.2.2.1
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨fn0, hfn0⟩ : ∃ fn0, T.ps.p[T.s.fns.length]? = some fn0 := by
    refine ⟨_, List.getElem?_eq_getElem ?_⟩
    rw [hlen]; simp [Src.lin, htp]
  have htop : T.baseView.top = some (T.base + T.s.fns.length) := by
    simp [baseViewOf, Src.topAt, htp]
  have hok := F.own (T.base + T.s.fns.length) fn0 ((viewP_own T.out T.ps _).trans hfn0)
    (Nat.le_add_right _ _)
  simp only [BaseView.fnOk, Bool.and_eq_true] at hok
  have hinv0 : T.baseView.Inv D T.topMem (linEntry (T.base + T.s.fns.length) f h w) := by
    refine ⟨Nat.le_add_right _ _, ⟨D, by simp only [linEntry, InBase, Part.topMem]; omega, fun _ => rfl, ?_⟩,
      trivial⟩
    simp only [linEntry]
    split at hok
    · rename_i e0 he0
      refine ⟨e0, he0, fun y c hy => ?_⟩
      have := (List.all_eq_true.1 hok.1) (y, c) hy
      have hseed : T.baseView.seed (T.base + T.s.fns.length) = [] := by
        simp [baseViewOf, Src.topAt, htp]
      rw [hseed] at this
      simp at this
    · cases hok.1
  have hinv := Sem.run_inv (osem Millipede.X64.κ D (T.viewM mm) (imps.map (Export.imp T.k))) ω
    (T.baseView.Inv D T.topMem)
    (fun _ _ hs => T.baseView.step_inv F hI' hIr' hD (fun _ => rfl) hs) n _ x hrun hinv0
  obtain ⟨sg, hsg, -, -⟩ := (hshape g' e he).sig
  have hg : g' < T.base := (List.getElem?_eq_some_iff.1 hsg).1
  obtain ⟨hm, hL⟩ := T.baseView.call_imp F hD hinv hf hc hg
  have hmg : T.baseView.mem g' = sg.memNeed := by
    simp only [baseViewOf, hg, ite_true, List.getElem?_toArray, hsg, Option.map_some,
      Option.getD_some]
  rw [hmg] at hm hL
  refine Part.inRegion_of (hshape g' e he) hsg hm fun L hBL => hL L ?_
  simp only [baseViewOf, List.getElem?_toArray, hsg, List.mem_filterMap]
  exact ⟨(Flat.BP, L), hBL, by simp⟩

end Millipede.Comp.X64
