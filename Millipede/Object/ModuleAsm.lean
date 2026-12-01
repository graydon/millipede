module

public import Millipede.Object.ModuleSelect

@[expose] public section

/-!
# Assembly of a renamed program

A module's object is the object of the module's selected program with every symbol renamed. When
the renaming is one to one on the names the program defines and exports, that object is the
object of the renamed program, because renaming a symbolic instruction changes neither its size
nor its bytes, only the symbol of its relocations.
-/

namespace Millipede.Mod

open Asm

variable {A : Arch}

/-- The relocation with its symbol renamed by `f`. -/
def renR (f : String → String) (r : Reloc) : Reloc := { r with sym := f r.sym }

/-- The symbol with its name renamed by `f`. -/
def renSym (f : String → String) (s : Symbol) : Symbol := { s with name := f s.name }

/-- The program with every symbol renamed by `symRen`. -/
def renP (ren : (String → String) → A.SInstr → A.SInstr) (symRen : String → String) (P : Prog A) :
    Prog A :=
  { funs := P.funs.map (renFn ren symRen), data := P.data.map fun d => (symRen d.1, d.2), main := P.main,
    bss := P.bss.map fun b => (symRen b.1, b.2) }

/-- What renaming a symbolic instruction keeps: its size, its bytes and its relocations up to
their symbol, and its resolution with the renaming composed into the references. -/
structure RenLaws (asm : Assembler A) (ren : (String → String) → A.SInstr → A.SInstr) : Prop where
  size : ∀ f si, A.size (ren f si) = A.size si
  asmSI : ∀ f lab off si, asm.asmSI lab off (ren f si) =
    (asm.asmSI lab off si).map fun r => (r.1, r.2.map (renR f))
  resolve : ∀ f symRen a si, A.resolve symRen a (ren f si) = A.resolve (fun r => symRen (Ref.ren f r)) a si

section
variable {asm : Assembler A} {ren : (String → String) → A.SInstr → A.SInstr} (RL : RenLaws asm ren)
  {symRen : String → String}
include RL

theorem seqSize_ren : ∀ l : List A.SInstr, seqSize A (l.map (ren symRen)) = seqSize A l
  | [] => rfl
  | i :: is => by simp [seqSize, RL.size, seqSize_ren is]

theorem blocksOff_ren : ∀ (bs : List (List A.SInstr)) (l : Nat),
    blocksOff A (bs.map (·.map (ren symRen))) l = blocksOff A bs l
  | _, 0 => by cases ‹List (List A.SInstr)› <;> rfl
  | [], _ + 1 => rfl
  | b :: bs, l + 1 => by simp [blocksOff, seqSize_ren RL, blocksOff_ren bs l]

theorem fnLabels_ren (f : Asm.Fn A) (off : Nat) : fnLabels (renFn ren symRen f) off = fnLabels f off := by
  funext l
  simp [fnLabels, renFn, Fn.labelOff, seqSize_ren RL, blocksOff_ren RL]

omit RL in
theorem code_ren (f : Asm.Fn A) : (renFn ren symRen f).code = f.code.map (ren symRen) := by
  simp [renFn, Fn.code, List.map_flatten]

theorem asmSeq_ren {lab : Nat → Option Nat} : ∀ (l : List A.SInstr) (off : Nat)
    {bs : List UInt8} {rs : List Reloc}, asmSeq asm lab off l = .ok (bs, rs) →
    asmSeq asm lab off (l.map (ren symRen)) = .ok (bs, rs.map (renR symRen))
  | [], _, _, _, h => by cases h; rfl
  | i :: is, off, bs, rs, h => by
    obtain ⟨b₁, r₁, bs', r₂, h1, h2, rfl, rfl⟩ := asmSeq_cons_inv h
    have ih := asmSeq_ren is (off + A.size i) h2
    simp only [List.map_cons, asmSeq, RL.asmSI, h1, Except.map, RL.size, ih, bind, Except.bind,
      pure, Except.pure, List.map_append]

theorem asmFns_ren {ex : List String} : ∀ (fs : List (Asm.Fn A)) (off : Nat)
    {bs : List UInt8} {rs : List Reloc} {ss : List Symbol},
    (∀ f ∈ fs, (ex.map symRen).contains (symRen f.name) = ex.contains f.name) →
    asmFns asm ex off fs = .ok (bs, rs, ss) →
    asmFns asm (ex.map symRen) off (fs.map (renFn ren symRen)) = .ok (bs, rs.map (renR symRen), ss.map (renSym symRen))
  | [], _, _, _, _, _, h => by cases h; rfl
  | f :: fs, off, bs, rs, ss, hex, h => by
    simp only [asmFns, bind, Except.bind] at h
    split at h
    · cases h
    rename_i r hr
    split at h
    · cases h
    rename_i r' hr'
    cases h
    have h1 := asmSeq_ren RL (symRen := symRen) f.code off hr
    have h2 := asmFns_ren fs (off + r.1.length) (fun g hg => hex g (List.mem_cons_of_mem _ hg)) hr'
    simp only [List.map_cons, asmFns, fnLabels_ren RL, code_ren, h1, h2, bind, Except.bind,
      pure, Except.pure, List.map_append]
    simp only [renFn]; rw [hex f List.mem_cons_self]; rfl

omit RL in
theorem asmData_ren {ex : List String} :
    ∀ (ds : List (String × List UInt8)) (off : Nat), (∀ d ∈ ds, (ex.map symRen).contains (symRen d.1) = ex.contains d.1) →
    asmData (ex.map symRen) off (ds.map fun d => (symRen d.1, d.2)) =
      ((asmData ex off ds).1, (asmData ex off ds).2.map (renSym symRen))
  | [], _, _ => rfl
  | d :: ds, off, h => by
    simp only [List.map_cons, asmData, h d List.mem_cons_self,
      asmData_ren ds _ fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

end

end Millipede.Mod

namespace Millipede.Mod
open Asm
variable {A : Arch} {symRen : String → String}

theorem asmBss_ren {ex : List String} :
    ∀ (bs : List (String × Nat)) (off : Nat), (∀ b ∈ bs, (ex.map symRen).contains (symRen b.1) = ex.contains b.1) →
    asmBss (ex.map symRen) off (bs.map fun b => (symRen b.1, b.2)) =
      ((asmBss ex off bs).1, (asmBss ex off bs).2.map (renSym symRen))
  | [], _, _ => rfl
  | b :: bs, off, h => by
    simp only [List.map_cons, asmBss, h b List.mem_cons_self,
      asmBss_ren bs _ fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ l : List α, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj l (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) hn.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact hn.1 (h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he ▸ hb)

theorem asmFns_names {asm : Assembler A} {ex : List String} : ∀ (fs : List (Asm.Fn A)) (off : Nat)
    {bs : List UInt8} {rs : List Reloc} {ss : List Symbol},
    asmFns asm ex off fs = .ok (bs, rs, ss) → ss.map (·.name) = fs.map (·.name)
  | [], _, _, _, _, h => by cases h; rfl
  | f :: fs, off, bs, rs, ss, h => by
    simp only [asmFns, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i r' hr'
    cases h
    simp [asmFns_names fs _ hr']

theorem asmData_names (ex : List String) : ∀ (ds : List (String × List UInt8)) (off : Nat),
    (asmData ex off ds).2.map (·.name) = ds.map (·.1)
  | [], _ => rfl
  | d :: ds, off => by simp [asmData, asmData_names ex ds]

theorem asmBss_names (ex : List String) : ∀ (bs : List (String × Nat)) (off : Nat),
    (asmBss ex off bs).2.map (·.name) = bs.map (·.1)
  | [], _ => rfl
  | b :: bs, off => by simp [asmBss, asmBss_names ex bs]

/-- Assembling a program renamed by `symRen`, with the exports renamed, gives the renamed object,
when `symRen` is one to one on the exports and the names the program defines. -/
theorem assembleObj_ren {asm : Assembler A} {ren : (String → String) → A.SInstr → A.SInstr}
    (RL : RenLaws asm ren) {ex : List String} {P : Asm.Prog A} {obj : Obj}
    (h : assembleObj asm ex P = .ok obj)
    (hinj : ∀ a ∈ ex ++ P.defNames, ∀ b ∈ ex ++ P.defNames, symRen a = symRen b → a = b) :
    assembleObj asm (ex.map symRen) (renP ren symRen P) = .ok (obj.rename symRen) := by
  have hex : ∀ n ∈ P.defNames, (ex.map symRen).contains (symRen n) = ex.contains n := by
    intro n hn
    simp only [List.contains_eq_any_beq, List.any_map, Function.comp_def]
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, beq_iff_eq]
    exact ⟨fun ⟨a, ha, he⟩ => ⟨a, ha, hinj a (List.mem_append_left _ ha) n
      (List.mem_append_right _ hn) he.symm ▸ rfl⟩, fun ⟨a, ha, he⟩ => ⟨a, ha, he ▸ rfl⟩⟩
  simp only [assembleObj, bind, Except.bind] at h ⊢
  split at h
  · cases h
  rename_i r hr
  simp only [renP]
  rw [asmFns_ren RL P.funs 0 (fun f hf => hex _ (by simp [Asm.Prog.defNames]; exact Or.inl ⟨f, hf, rfl⟩)) hr]
  simp only [pure, Except.pure] at h ⊢
  simp only [asmData_ren P.data 0 (fun d hd => hex _ (by simp [Asm.Prog.defNames]; exact Or.inr (Or.inl ⟨d.2, hd⟩))),
    asmBss_ren P.bss 0 (fun b hb => hex _ (by simp [Asm.Prog.defNames]; exact Or.inr (Or.inr ⟨b.2, hb⟩)))]
  have hnm : (r.2.2 ++ (asmData ex 0 P.data).2 ++ (asmBss ex 0 P.bss).2).map (·.name) = P.defNames := by
    simp [Asm.Prog.defNames, asmFns_names P.funs 0 hr, asmData_names, asmBss_names]
  split at h
  · rename_i hsz
    split at h
    · rename_i hn
      cases h
      have hn' : Link.namesNodup ((List.map (renSym symRen) r.2.2 ++ (asmData ex 0 P.data).2.map (renSym symRen) ++
          (asmBss ex 0 P.bss).2.map (renSym symRen)).map (·.name)) = true := by
        simp only [Link.namesNodup, decide_eq_true_eq, List.map_append, List.map_map] at hn ⊢
        have := nodup_map_inj (f := symRen) _ (fun a ha b hb => hinj a (List.mem_append_right _ (hnm ▸ ha))
          b (List.mem_append_right _ (hnm ▸ hb))) (by simpa using hn)
        simpa [renSym, Function.comp_def] using this
      simp only [hsz, hn', ↓reduceIte, true_and]
      simp [Obj.rename, renR]; rfl
    · cases h
  · cases h

end Millipede.Mod

namespace Millipede.Mod

/-- Renaming an x64 symbolic instruction keeps what assembly reads of it. -/
theorem x64_renLaws : RenLaws X64.asm X64.SI.ren where
  size f si := by cases si <;> rfl
  asmSI f lab off si := by
    cases si with
    | op i => rfl
    | jmp r | jcc _ r | call r | lea _ r =>
      cases r with
      | sym s => simp [X64.asm, X64.asmSI, X64.SI.ren, Asm.Ref.ren, Except.map, X64.pcReloc, renR,
          X64.SI.size]
      | label l =>
        simp only [X64.asm, X64.asmSI, X64.SI.ren, Asm.Ref.ren]
        cases X64.localRel lab l _ <;> rfl
  resolve f symRen a si := by cases si <;> rfl

/-- Renaming an arm64 symbolic instruction keeps what assembly reads of it. -/
theorem a64_renLaws : RenLaws A64.asm Asm.WSI.ren where
  size _ _ := rfl
  asmSI f lab off si := by
    cases si with
    | op i => simp only [Asm.WSI.ren, A64.asm, Asm.wordAsm, Asm.wordSI]; split <;> rfl
    | fix k i r =>
      cases r <;> simp only [Asm.WSI.ren, Asm.Ref.ren, A64.asm, Asm.wordAsm, Asm.wordSI] <;>
        cases A64.W.word i <;> cases A64.W.fixable k i <;> simp [Except.map, renR] <;> split <;>
          (try split) <;> (try split) <;> simp_all
  resolve f symRen a si := by cases si <;> rfl

end Millipede.Mod

namespace Millipede.Mod

open Asm

variable {A : Arch} {asm : Assembler A} {ren : (String → String) → A.SInstr → A.SInstr}
  {symRen : String → String}

theorem resolveAt_ren (RL : RenLaws asm ren) (refAddr0 : Ref → Option UInt64) :
    ∀ (a : UInt64) (l : List A.SInstr),
      resolveAt A refAddr0 a (l.map (ren refAddr)) = resolveAt A (fun r => refAddr0 (r.ren refAddr)) a l
  | _, [] => rfl
  | a, i :: is => by
    simp only [List.map_cons, resolveAt, RL.resolve, RL.size, resolveAt_ren RL refAddr0 _ is]

theorem refAddr_ren (RL : RenLaws asm ren) (f : Asm.Fn A) (symTab : String → Option UInt64)
    (base : UInt64) : (fun r => (renFn ren symRen f).refAddr symTab base (r.ren symRen)) = f.refAddr (fun s => symTab (symRen s)) base := by
  funext r
  cases r with
  | label l =>
    simp [Fn.refAddr, Ref.ren, renFn, Fn.labelOff, seqSize_ren RL, blocksOff_ren RL]
  | sym s => rfl

theorem bytes_ren (RL : RenLaws asm ren) (f : Asm.Fn A) (symTab : String → Option UInt64)
    (base : UInt64) : (renFn ren symRen f).bytes symTab base = f.bytes (fun s => symTab (symRen s)) base := by
  simp only [Fn.bytes, Fn.resolve, code_ren, resolveAt_ren RL, refAddr_ren RL]

/-- The renamed program is loaded under `symTab` exactly when the program is loaded under `symTab`
after the renaming. -/
theorem loaded_ren (RL : RenLaws asm ren) {P : Asm.Prog A} {symTab : String → Option UInt64}
    {m : Memory} (h : (renP ren symRen P).Loaded symTab m) : P.Loaded (fun s => symTab (symRen s)) m := by
  refine ⟨fun f hf => ?_, fun d hd => ?_⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := h.1 _ (List.mem_map_of_mem hf) a ha
    exact ⟨bs, by rw [← bytes_ren RL]; exact h2, h3⟩
  · exact h.2 _ (List.mem_map_of_mem (f := fun d : String × List UInt8 => (symRen d.1, d.2)) hd)

theorem bssAt_ren {P : Asm.Prog A} {symTab : String → Option UInt64} {m : Memory}
    (h : (renP ren symRen P).BssAt symTab m) : P.BssAt (fun s => symTab (symRen s)) m :=
  fun _ hb => h _ (List.mem_map_of_mem (f := fun b : String × Nat => (symRen b.1, b.2)) hb)

end Millipede.Mod
