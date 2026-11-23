import Millipede.Top.Modules

/-!
# What the checks of single modules establish for the linked program

A module's budget check uses, at a call into another module, the bound that the callee's
signature records in place of the callee's potential, and the module that defines the callee
checks that its potential is at most that bound. `codeOk_of_le` shows that the check of one
function against bounds at least the callees' potentials implies its check against the
potentials, so a certificate made of the modules' own potentials passes the whole-program budget
check function by function. `le_slack` gives the defining module's side.

The linker computes the stack bound from each function's frame and callees alone. `stackOf_eq`
shows that this is the stack bound `Lin.Prog.stackBytes` of the program, so the linked image asks
for exactly the stack of its Lin program, as a whole-program image does.

`compile_congr` shows that a module's compile reads the signatures it is given only at the
functions it imports.

No theorem yet carries the statement of `compile_sound` to the compiler that compiles module by
module. Its proof needs the agreement, function by function, of each pass of a module's compile
with the same pass of the whole-program backend on the program the modules' functions make
together, and a refinement between the linearized program and its functions renumbered module by
module.
-/

namespace Millipede.Mod

open Lin (Instr)

/-! ## The budget -/

section Budget
variable {ins : Sel.InsCount} {rl : Nat → Nat} {κ : CostModel} {N N' : Sel.Cert} {i : Nat}
  {fn : Lin.Fn}

/-- The local budget check of one instruction holds for the certificate `N` when it holds for
`N'`, the two agree on function `i`, and at a call `N'` bounds the callee's entry potential from
above. -/
theorem instrOk_of_le (hown : ∀ pc, N' i pc = N i pc) {pc : Nat} {v : Int} {instr : Instr}
    (hcall : ∀ g a d, instr = .call g a d → ∀ e', N' g 0 = some e' →
      ∃ e, N g 0 = some e ∧ e ≤ e')
    (h : Sel.instrOk ins rl κ N' i pc fn v instr = true) :
    Sel.instrOk ins rl κ N i pc fn v instr = true := by
  cases instr with
  | call g a d =>
    simp only [Sel.instrOk] at h ⊢
    rw [hown] at h
    revert h
    cases hN' : N' g 0 with
    | none => simp
    | some e' =>
      obtain ⟨e, he, hle⟩ := hcall g a d rfl e' hN'
      rw [he]
      cases N i (pc + 1) with
      | none => simp
      | some w =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  | jz c l =>
    cases c <;> simp only [Sel.instrOk, Sel.succOk, hown] at h ⊢ <;> exact h
  | tick t => simp only [Sel.instrOk, hown] at h ⊢; exact h
  | _ => simp only [Sel.instrOk, Sel.succOk, hown] at h ⊢; exact h

/-- The local budget checks of a function's code hold for `N` when they hold for a certificate
`N'` that agrees with `N` on the function and bounds the entry potential of every callee. -/
theorem codeOk_of_le (hown : ∀ pc, N' i pc = N i pc)
    (hcall : ∀ g a d, Instr.call g a d ∈ fn.code → ∀ e', N' g 0 = some e' →
      ∃ e, N g 0 = some e ∧ e ≤ e') :
    ∀ (code : List Instr) (pc : Nat), (∀ x ∈ code, x ∈ fn.code) →
      Sel.codeOk ins rl κ N' i fn pc code = true → Sel.codeOk ins rl κ N i fn pc code = true
  | [], _, _, _ => rfl
  | x :: xs, pc, hsub, h => by
    simp only [Sel.codeOk, Bool.and_eq_true] at h ⊢
    refine ⟨?_, codeOk_of_le hown hcall xs (pc + 1) (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) h.2⟩
    have h1 := h.1
    rw [hown] at h1
    split at h1
    · exact instrOk_of_le hown (fun g a d he => hcall g a d (he ▸ hsub x List.mem_cons_self)) h1
    · rfl

/-- A function of the program passes the whole-program budget check with the certificate `N`
when its module checked it with the certificate `N'`, which agrees with `N` on the function and at
each callee's entry gives the callee's recorded bound, and each callee's potential `N g 0` is at
most that bound. -/
theorem funOk_of_recorded (hown : ∀ pc, N' i pc = N i pc)
    (hcall : ∀ g a d, Instr.call g a d ∈ fn.code → ∀ e', N' g 0 = some e' →
      ∃ e, N g 0 = some e ∧ e ≤ e')
    (h : Sel.codeOk ins rl κ N' i fn 0 fn.code = true) :
    Sel.codeOk ins rl κ N i fn 0 fn.code = true :=
  codeOk_of_le hown hcall fn.code 0 (fun _ h => h) h

/-- The bound a module records for a function's entry potential is at least the potential. -/
theorem recorded_ge {v e : Int} (h : slack v = e) : v ≤ e := h ▸ le_slack v

end Budget

/-! ## The stack -/

/-- `callMax` reads only the callees of the code. -/
theorem callMax_eq (acc : List Nat) : ∀ code : List Instr,
    Lin.callMax acc code = Lin.callMax acc ((callees ⟨"", 0, code, []⟩).map (.call · [] 0))
  | [] => rfl
  | x :: xs => by
    have ih := callMax_eq acc xs
    cases x <;> simp_all [Lin.callMax, callees]

/-- The callees of a function whose code is calls of `l` are `l`. -/
theorem callees_calls (n : String) (fr : Nat) (r : List Flat.Operand) : ∀ l : List Nat,
    callees ⟨n, fr, l.map (.call · [] 0), r⟩ = l
  | [] => rfl
  | g :: l => by
    have := callees_calls n fr r l
    simp only [callees, List.map_cons, List.filterMap_cons] at this ⊢
    rw [this]

/-- The needs of two lists of functions with the same frames and callees are equal. -/
theorem needsFrom_congr (φ : FrameModel) : ∀ (fs gs : List Lin.Fn) (acc : List Nat),
    fs.map (fun f => (f.frame, callees f)) = gs.map (fun f => (f.frame, callees f)) →
    Lin.needsFrom φ acc fs = Lin.needsFrom φ acc gs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | f :: fs, g :: gs, acc, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hf, hc⟩, hr⟩ := h
    simp only [Lin.needsFrom, Lin.fnNeed]
    have : Lin.callMax acc f.code = Lin.callMax acc g.code := by
      rw [callMax_eq acc f.code, callMax_eq acc g.code]
      simp only [callees] at hc ⊢
      rw [hc]
    rw [hf, this]
    exact needsFrom_congr φ fs gs _ hr

/-- The linker's stack bound, from the frame and the callees of every function, is the program's
stack bound. -/
theorem stackOf_eq (φ : FrameModel) (P : Lin.Prog) :
    stackOf φ (P.funs.map fun f => (f.frame, callees f)) P.main = P.stackBytes φ := by
  unfold stackOf Lin.Prog.stackBytes Lin.needs
  rw [List.map_map]
  congr 1
  apply needsFrom_congr
  simp only [List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp, Prod.mk.injEq, true_and]
  exact callees_calls _ _ _ _

/-! ## A module's object depends on its imports' signatures only -/

theorem mapM_congr {α β ε : Type} {f g : α → Except ε β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x List.mem_cons_self,
      mapM_congr (l := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem importSigs_congr {s : Src} {sigs sigs' : String → Option Sig}
    (h : ∀ n ∈ s.imports, sigs n = sigs' n) : importSigs s sigs = importSigs s sigs' := by
  unfold importSigs
  exact mapM_congr fun n hn => by simp only [h n hn]

/-- A module's compile reads the signatures it is given only at the functions it imports: two
lookups that agree there give the same object, the same exports and the same refusal. So a change
of an imported function's body that keeps its signature gives the importing module the same
object bytes. -/
theorem compile_congr (T : Tgt) (o : Compile.Options) (s : Src) {sigs sigs' : String → Option Sig}
    (h : ∀ n ∈ s.imports, sigs n = sigs' n) : compile T o s sigs = compile T o s sigs' := by
  unfold compile
  rw [importSigs_congr h]

/-! ## Checks of a program made of modules

The whole-program backend checks a program function by function, and a program linked from
modules is the modules' functions one after another. `all2_append` splits such a check at a
module's boundary, and `linT_mapCalls` shows that renumbering the calls of a function in table
form renumbers the calls of its Lin code and changes nothing else, which is what relates a
module's own numbers to the numbers of the linked program. -/

theorem all2_append {α β : Type} (f : Nat → α → β → Bool) :
    ∀ (k : Nat) (a : List α) (b : List β) (a' : List α) (b' : List β), b.length = a.length →
      RegAlloc.all2 f k (a ++ a') (b ++ b') = (RegAlloc.all2 f k a b && RegAlloc.all2 f (k + a.length) a' b')
  | k, [], [], a', b', _ => by simp [RegAlloc.all2]
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h
  | k, x :: a, y :: b, a', b', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, RegAlloc.all2, all2_append f (k + 1) a b a' b' h, Bool.and_assoc,
      List.length_cons]
    rw [show k + 1 + a.length = k + (a.length + 1) by omega]

/-- A Lin instruction with every call's callee `g` renamed to `f g`. -/
def _root_.Millipede.Lin.Instr.mapCall (f : Nat → Nat) : Instr → Instr
  | .call g args d => .call (f g) args d
  | i => i

theorem len_mapCalls (f : Nat → Nat) : ∀ s : Flat.Tab.Stmt, (s.mapCalls f).len = s.len
  | .seq a b | .ite _ a b | .while a _ b => by
    simp only [Flat.Tab.Stmt.mapCalls, Flat.Tab.Stmt.len, len_mapCalls f a, len_mapCalls f b]
  | .skip | .mov .. | .bin .. | .load .. | .store .. | .call .. | .ext .. | .tick _ => rfl

theorem linT_mapCalls (f : Nat → Nat) :
    ∀ (s : Flat.Tab.Stmt) (pc : Nat), Lin.linT (s.mapCalls f) pc = (Lin.linT s pc).map (Lin.Instr.mapCall f)
  | .seq a b, pc => by
    simp only [Flat.Tab.Stmt.mapCalls, Lin.linT, linT_mapCalls f a, linT_mapCalls f b,
      len_mapCalls, List.map_append]
  | .ite c t e, pc => by
    simp only [Flat.Tab.Stmt.mapCalls, Lin.linT, linT_mapCalls f t, linT_mapCalls f e,
      len_mapCalls, List.map_append, List.map_cons, List.map_nil, Lin.Instr.mapCall]
  | .while p c b, pc => by
    simp only [Flat.Tab.Stmt.mapCalls, Lin.linT, linT_mapCalls f p, linT_mapCalls f b,
      len_mapCalls, List.map_append, List.map_cons, List.map_nil, Lin.Instr.mapCall]
  | .skip, _ | .mov .., _ | .bin .., _ | .load .., _ | .store .., _ | .call .., _ | .ext .., _
  | .tick _, _ => rfl

/-- Renumbering the calls of a function in table form renumbers the calls of its Lin function. -/
theorem linFn_mapCalls (f : Nat → Nat) (fn : Flat.Tab.Fn) :
    Lin.linFn { fn with body := fn.body.mapCalls f } =
      { Lin.linFn fn with code := (Lin.linFn fn).code.map (Lin.Instr.mapCall f) } := by
  simp [Lin.linFn, linT_mapCalls, Lin.Instr.mapCall]

end Millipede.Mod

namespace Millipede

/-- The statement of `compile_sound` for the compiler that compiles a program module by module, on
both targets, for every setting of the options and every assignment of functions to modules. -/
def Mod.compileModular_sound.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String),
    CompileSound.Statement (compileModular o modOf top) x64Linux ∧
      CompileSound.Statement (compileModular o modOf top) arm64Linux

end Millipede
