module

public import Millipede.Object.ModuleLock

@[expose] public section

/-!
# Returns through a module's passes

Every function of a module's table becomes a Lin function whose code ends in `ret`. Each pass of
the backend either rewrites a function instruction by instruction or puts copies at its entry, and
every rewrite keeps a `ret` as a `ret`. So each allocated function of a compiled module that comes
from its table contains `ret`, and the entry function contains none.
-/

namespace Millipede.Mod

open Lin (Instr)

/-- A Lin function whose code contains `ret` (proof-only). -/
def HasRet (fn : Lin.Fn) : Prop := Instr.ret ∈ fn.code

/-- A check of two lists of instructions position by position, which pairs a `ret` only with a
`ret`, carries a `ret` of the first list to the second. -/
theorem all2_ret {F : Nat → Instr → Instr → Bool} (hF : ∀ k b, F k .ret b = true → b = .ret) :
    ∀ {k : Nat} {as bs : List Instr}, RegAlloc.all2 F k as bs = true → .ret ∈ as → .ret ∈ bs
  | _, [], _, _, h => by simp at h
  | _, _ :: _, [], h, _ => by simp [RegAlloc.all2] at h
  | k, a :: as, b :: bs, h, hr => by
    simp only [RegAlloc.all2, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hr with rfl | hr
    · rw [hF k b h.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (all2_ret hF h.2 hr)

/-- The Lin function of a table function contains `ret`. -/
theorem linFn_hasRet (f : Flat.Tab.Fn) : HasRet (Lin.linFn f) := by
  simp [HasRet, Lin.linFn]

theorem idOpsFn_hasRet {fn : Lin.Fn} (h : HasRet fn) : HasRet (RegAlloc.idOpsFn fn) :=
  List.mem_map.2 ⟨_, h, rfl⟩

/-- Entry copies keep a `ret`. -/
theorem fnWith_hasRet {pre : List Instr} {fn : Lin.Fn} (h : HasRet fn) :
    HasRet (RegAlloc.EntryCopy.fnWith pre fn) :=
  List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)

/-- The branch pass's check pairs a `ret` only with a `ret`. -/
theorem instrRw_ret {code : Nat → Option Instr} {G : Nat → List RegAlloc.Branch.Fact} {pc : Nat}
    {b : Instr} (h : RegAlloc.Branch.instrRw code G pc .ret b = true) : b = .ret := by
  cases b <;> simp_all [RegAlloc.Branch.instrRw]

theorem branchFnOk_hasRet {FS : Array (Array (List RegAlloc.Branch.Fact))} {i : Nat}
    {fn fn' : Lin.Fn} (h : RegAlloc.Branch.fnOk FS i fn fn' = true) (hr : HasRet fn) : HasRet fn' := by
  simp only [RegAlloc.Branch.fnOk, Bool.and_eq_true] at h
  exact all2_ret (fun _ _ hb => instrRw_ret (by
    simp only [Bool.and_eq_true] at hb; exact hb.1.1)) h.2 hr

/-- The allocation's check pairs a `ret` only with a `ret`. -/
theorem instrOk_ret {rl : Nat → Nat} {maps : Array (Array RegAlloc.LocMap)} {i pc : Nat}
    {ret ret' : List Flat.Operand} {b : Instr}
    (h : RegAlloc.instrOk rl maps i pc ret ret' .ret b = true) : b = .ret := by
  cases b <;> simp_all [RegAlloc.instrOk]

theorem allocFnOk_hasRet {rl : Nat → Nat} {maps : Array (Array RegAlloc.LocMap)} {i : Nat}
    {fn fn' : Lin.Fn} (h : RegAlloc.fnOk rl maps i fn fn' = true) (hr : HasRet fn) : HasRet fn' := by
  simp only [RegAlloc.fnOk, Bool.and_eq_true] at h
  exact all2_ret (fun _ _ => instrOk_ret) h.2 hr

/-- A property of functions that each pass keeps holds of the allocated function `j` of a module
when it holds of the module's function `j` before the passes. -/
theorem PassFacts.keeps {T : Tgt} {o : Compile.Options} {sigs : Nat → Option Sig} {base : Nat}
    {own : List Lin.Fn} {ps : Passes} (F : PassFacts T o sigs base own ps) (Q : Lin.Fn → Prop)
    (hid : ∀ fn, Q fn → Q (RegAlloc.idOpsFn fn))
    (hbr : ∀ FS i fn fn', RegAlloc.Branch.fnOk FS i fn fn' = true → Q fn → Q fn')
    (hcp : ∀ base cs zs n j fn, Q fn → Q (RegAlloc.EntryCopy.fnWith (entryPre base cs zs n j fn) fn))
    (hal : ∀ rl maps i fn fn', RegAlloc.fnOk rl maps i fn fn' = true → Q fn → Q fn')
    {j : Nat} {fn₀ fn : Lin.Fn} (h₀ : own[j]? = some fn₀) (hq : Q fn₀) (hj : ps.p[j]? = some fn) :
    Q fn := by
  obtain ⟨l1, lq, lp, -, lqb⟩ := F.lengths
  have hlt : j < own.length := (List.getElem?_eq_some_iff.1 h₀).1
  -- the identity operations
  obtain ⟨f1, h1, hq1⟩ : ∃ f1, ps.f1[j]? = some f1 ∧ Q f1 := by
    rw [F.f1]; split
    · exact ⟨_, by simp [h₀], hid _ hq⟩
    · exact ⟨_, h₀, hq⟩
  -- the branch pass
  obtain ⟨qb, hb, hqb⟩ : ∃ qb, ps.qb[j]? = some qb ∧ Q qb := by
    obtain ⟨qb, hb⟩ : ∃ qb, ps.qb[j]? = some qb :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨qb, hb, ?_⟩
    have hf := all2_get F.front j f1 qb h1 hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hf
    rcases hf.1 with hoff | hok
    · rw [F.noBranch hoff, h1] at hb; cases hb; exact hq1
    · exact hbr _ _ _ _ hok hq1
  -- the entry copies
  obtain ⟨q, hqj, hqq⟩ : ∃ q, ps.q[j]? = some q ∧ Q q := by
    rw [F.qc, withCopies_get, hb]
    exact ⟨_, rfl, hcp _ _ _ _ _ _ hqb⟩
  -- the allocation
  have ha := all2_get F.alloc j q fn hqj hj
  simp only [Bool.and_eq_true] at ha
  exact hal _ _ _ _ _ ha.1.1.1.1.1.2 hqq

/-- Each allocated function of a compiled module that comes from a function of its table contains
`ret`. -/
theorem ModRun.shape {T : Tgt} {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun T o s out ps) {j : Nat} {fn : Lin.Fn} (hj : ps.p[j]? = some fn)
    (hlt : j < s.fns.length) : HasRet fn := by
  have F := PassFacts.of M.passes
  have h₀ : s.lin[j]? = some (Lin.linFn s.fns[j]) := by
    simp only [Src.lin]; rw [List.getElem?_append_left (by simpa using hlt)]
    simp [List.getElem?_eq_getElem hlt]
  exact F.keeps HasRet (fun _ => idOpsFn_hasRet) (fun _ _ _ _ => branchFnOk_hasRet)
    (fun _ _ _ _ _ _ => fnWith_hasRet) (fun _ _ _ _ _ => allocFnOk_hasRet) h₀ (linFn_hasRet _) hj

/-! ## The entry function has no `ret` -/

/-- A Lin function whose code contains no `ret` (proof-only). -/
def NoRet (fn : Lin.Fn) : Prop := Instr.ret ∉ fn.code

/-- A check of two lists of instructions position by position, which pairs a `ret` of the second
list only with a `ret`, keeps the second list free of `ret` when the first is. -/
theorem all2_noRet {F : Nat → Instr → Instr → Bool} (hF : ∀ k a, F k a .ret = true → a = .ret) :
    ∀ {k : Nat} {as bs : List Instr}, RegAlloc.all2 F k as bs = true → .ret ∉ as → .ret ∉ bs
  | _, _, [], _, _, h => by simp at h
  | _, [], _ :: _, h, _, _ => by simp [RegAlloc.all2] at h
  | k, a :: as, b :: bs, h, hn, hx => by
    simp only [RegAlloc.all2, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with he | hx
    · subst he; exact hn (hF k a h.1 ▸ List.mem_cons_self)
    · exact all2_noRet hF h.2 (fun hr => hn (List.mem_cons_of_mem _ hr)) hx

/-- A statement in table form linearizes to code without `ret`. -/
theorem linT_noRet : ∀ (st : Flat.Tab.Stmt) (pc : Nat), Instr.ret ∉ Lin.linT st pc
  | .skip, _ | .mov .., _ | .bin .., _ | .load .., _ | .store .., _ | .call .., _ | .ext .., _
  | .tick _, _ | .block _, _ => by simp [Lin.linT]
  | .seq a b, pc => by
    simp only [Lin.linT, List.mem_append, not_or]; exact ⟨linT_noRet a _, linT_noRet b _⟩
  | .ite _ t e, pc => by
    simp only [Lin.linT, List.mem_append, not_or]
    exact ⟨⟨⟨by simp, linT_noRet t _⟩, by simp⟩, linT_noRet e _⟩
  | .while pre _ body, pc => by
    simp only [Lin.linT, List.mem_append, not_or]
    exact ⟨⟨⟨linT_noRet pre _, by simp⟩, linT_noRet body _⟩, by simp⟩

theorem idOpsFn_noRet {fn : Lin.Fn} (h : NoRet fn) : NoRet (RegAlloc.idOpsFn fn) := by
  intro hx
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
  have : i = .ret := by
    revert he; unfold RegAlloc.idOp; split
    · split <;> intro h <;> cases h
    · exact id
  exact h (this ▸ hi)

/-- Entry zeros and copies, which are slot writes, add no `ret`. -/
theorem fnWith_noRet {base n j : Nat} {cs : Array (List Nat)} {zs : List Nat} {fn : Lin.Fn}
    (h : NoRet fn) : NoRet (RegAlloc.EntryCopy.fnWith (entryPre base cs zs n j fn) fn) := by
  intro hx
  rcases List.mem_append.1 hx with hx | hx
  · simp only [entryPre] at hx
    split at hx
    · cases hx
    · simp [RegAlloc.EntryCopy.zeroPre, RegAlloc.EntryCopy.zeroIns, RegAlloc.EntryCopy.copyPre,
        RegAlloc.EntryCopy.copyIns] at hx
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
    cases i <;> simp [RegAlloc.EntryCopy.shift] at he
    exact h hi

theorem branchFnOk_noRet {FS : Array (Array (List RegAlloc.Branch.Fact))} {i : Nat}
    {fn fn' : Lin.Fn} (h : RegAlloc.Branch.fnOk FS i fn fn' = true) (hn : NoRet fn) : NoRet fn' := by
  simp only [RegAlloc.Branch.fnOk, Bool.and_eq_true] at h
  refine all2_noRet (fun _ a hb => ?_) h.2 hn
  simp only [Bool.and_eq_true] at hb
  have hb := hb.1.1
  cases a with
  | jz c l => cases c <;> simp_all [RegAlloc.Branch.instrRw]
  | ret => rfl
  | _ => simp_all [RegAlloc.Branch.instrRw]

theorem allocFnOk_noRet {rl : Nat → Nat} {maps : Array (Array RegAlloc.LocMap)} {i : Nat}
    {fn fn' : Lin.Fn} (h : RegAlloc.fnOk rl maps i fn fn' = true) (hn : NoRet fn) : NoRet fn' := by
  simp only [RegAlloc.fnOk, Bool.and_eq_true] at h
  refine all2_noRet (fun _ a hb => ?_) h.2 hn
  cases a with
  | ret => rfl
  | _ => simp_all [RegAlloc.instrOk]

/-- The allocated entry function of a compiled module that holds it contains no `ret`, because
the entry function's code is the main statement followed by a jump back to the reactor loop. -/
theorem ModRun.top_noRet {T : Tgt} {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun T o s out ps) (ht : s.top.isSome = true) {fn : Lin.Fn}
    (hj : ps.p[s.fns.length]? = some fn) : NoRet fn := by
  have F := PassFacts.of M.passes
  obtain ⟨⟨m, fr, data⟩, htp⟩ := Option.isSome_iff_exists.1 ht
  have h₀ : s.lin[s.fns.length]? = some ⟨entrySym, fr, Lin.linT m 0 ++ [.jmp m.len], [], data⟩ := by
    simp [Src.lin, htp]
  refine F.keeps NoRet (fun _ => idOpsFn_noRet) (fun _ _ _ _ => branchFnOk_noRet)
    (fun _ _ _ _ _ _ => fnWith_noRet) (fun _ _ _ _ _ => allocFnOk_noRet) h₀ ?_ hj
  simp [NoRet, linT_noRet]

/-- A module without the entry function has only functions of its table. -/
theorem Src.lin_length_none {s : Src} (h : s.top = none) : s.lin.length = s.fns.length := by
  simp [Src.lin, h]

end Millipede.Mod
