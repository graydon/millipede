module

public import Millipede.Object.ModuleSel

@[expose] public section

/-!
# Selection of a renamed function

A module selects its functions in its view, where function `g` is named `Sel.fnSym g` and the
constant buffer of the extern call at position `pc` of function `i` is named `Sel.dataSym i pc`.
Its object renames these names into the names of the linked program. The program the modules make
together selects the renamed copy of each function under its own numbers. When the two renamings
agree on the names the function refers to, the selected code of every instruction is the same after
renaming, on x64 and on arm64.
-/

namespace Millipede.Asm

/-- The reference with its symbol renamed by `f`. -/
def Ref.ren (f : String → String) : Ref → Ref
  | .label l => .label l
  | .sym s => .sym (f s)

/-- The symbolic instruction of a word ISA with its symbol renamed by `f`. -/
def WSI.ren {I : Type} (f : String → String) : WSI I → WSI I
  | .op i => .op i
  | .fix k i r => .fix k i (r.ren f)

end Millipede.Asm

namespace Millipede.RegAlloc.A64Reg

open A64

@[simp] theorem ops_ren (f : String → String) (l : List A64.Instr) :
    (ops l).map (Asm.WSI.ren f) = ops l := by
  simp [ops, Asm.WSI.ren]

@[simp] theorem ren_comp_op (f : String → String) :
    Asm.WSI.ren f ∘ (Asm.WSI.op : A64.Instr → A64.SI) = Asm.WSI.op := rfl

@[simp] theorem memX_ren (f : String → String) (k c : Nat) (mb : Bool) (a : Flat.Operand)
    (off : UInt64) : (memX k c mb a off).map (Asm.WSI.ren f) = memX k c mb a off := by
  unfold memX memAddrR; split <;> simp

end Millipede.RegAlloc.A64Reg

namespace Millipede.X64

/-- The x64 symbolic instruction with its symbol renamed by `f`. -/
def SI.ren (f : String → String) : SI → SI
  | .op i => .op i
  | .jmp r => .jmp (r.ren f)
  | .jcc c r => .jcc c (r.ren f)
  | .call r => .call (r.ren f)
  | .lea d r => .lea d (r.ren f)

@[simp] theorem ops_ren (f : String → String) (l : List Instr) : (ops l).map (SI.ren f) = ops l := by
  simp [ops, SI.ren]

@[simp] theorem ren_comp_op (f : String → String) : SI.ren f ∘ SI.op = SI.op := rfl

@[simp] theorem memX_ren (f : String → String) (k c : Nat) (mb : Bool) (a : Flat.Operand)
    (off : UInt64) : (memX k c mb a off).map (SI.ren f) = memX k c mb a off := by
  unfold memX memAddrR; split <;> simp

end Millipede.X64

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

/-- A selected block and its data with every symbol renamed by `f`. -/
def renB {SI : Type} (ren : (String → String) → SI → SI) (f : String → String)
    (r : List SI × List (String × List UInt8)) : List SI × List (String × List UInt8) :=
  (r.1.map (ren f), r.2.map fun d => (f d.1, d.2))

variable {V P' : Lin.Prog} {lv lv' : LiveSets} {i i' : Nat} {renumbering : Nat → Nat} {fn : Lin.Fn}

/-- A renaming that keeps every embedded instruction, branch and jump keeps the blocks of `jmp`
and `jcmp`. -/
theorem brBlock_ren {A : Asm.Arch} {R : Type} (B : Sel.BrOps A R)
    {ren : (String → String) → A.SInstr → A.SInstr} {f : String → String}
    (hop : ∀ i, ren f (B.op i) = B.op i)
    (hbr : ∀ swap op r o l, (B.br swap op r o l).map (ren f) = B.br swap op r o l)
    (hj : ∀ l, ren f (B.jmp l) = B.jmp l) (s : Bool) (cs : List Lin.Cmp) (l : Nat) :
    (B.jcmpBlock s cs l).map (renB ren f) = B.jcmpBlock s cs l ∧
      (B.jmpBlock s l).map (renB ren f) = B.jmpBlock s l := by
  have hb := B.jcmpIs_map hop hbr l cs
  refine ⟨?_, by cases s <;> simp [Sel.BrOps.jmpBlock, Except.map, renB, hj]⟩
  cases s
  · simp only [Sel.BrOps.jcmpBlock, Bool.false_eq_true, ite_false]
    revert hb
    cases B.jcmpIs l cs <;> cases cs <;> simp [Except.map, renB]
  · simp [Sel.BrOps.jcmpBlock, Except.map, renB]

set_option allowUnsafeReducibility true in
attribute [local reducible] X64.isa A64.isa A64.W Asm.wordArch

/-- On x64, the block of a call is the same after renaming for two callees with the same frame,
returned words and live set at the entry, when the renamings agree on the callees' names. -/
theorem x64_callBlock_ren (k c : Nat) (mb : Sel.Flags) {lvo lvo' : Option LiveSets} {g g' : Nat}
    (a : List Flat.Operand) (d : Nat) (keep : Nat → Bool) {gf gf' : Option Lin.Fn}
    {symRen symRen' : String → String} (hg : gf'.map (fun f => (f.frame, f.ret.length)) =
      gf.map (fun f => (f.frame, f.ret.length)))
    (hl : RegAlloc.Live.liveIn lvo' g' 0 = RegAlloc.Live.liveIn lvo g 0)
    (hs : symRen' (Sel.fnSym g') = symRen (Sel.fnSym g)) :
    ((X64.calls k c mb).callBlock k c g' a d keep (RegAlloc.Live.liveIn lvo' g' 0) gf').map
        (renB X64.SI.ren symRen') =
      ((X64.calls k c mb).callBlock k c g a d keep (RegAlloc.Live.liveIn lvo g 0) gf).map
        (renB X64.SI.ren symRen) := by
  cases gf <;> cases gf' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at hg
  · rfl
  rename_i f f'
  simp only [Sel.CallOps.callBlock, hl, hg.1, hg.2]
  split
  · split <;> simp [Except.map, renB, Sel.CallOps.callIs, X64.calls, X64.selOps,
      X64.SI.ren, Asm.Ref.ren, hs]
  · rfl

/-- On x64 under the standard convention, the block of a call is the same after renaming for two
callees with the same frame, returned words and live set at the entry, when the renamings agree on
the callees' names. -/
theorem x64_abiCallBlock_ren (k c : Nat) (mb : Sel.Flags) {lvo lvo' : Option LiveSets} {g g' : Nat}
    (a : List Flat.Operand) (d : Nat) {gf gf' : Option Lin.Fn} {symRen symRen' : String → String}
    (hg : gf'.map (fun f => (f.frame, f.ret.length)) = gf.map (fun f => (f.frame, f.ret.length)))
    (hl : RegAlloc.Live.liveIn lvo' g' 0 = RegAlloc.Live.liveIn lvo g 0)
    (hs : symRen' (Sel.fnSym g') = symRen (Sel.fnSym g)) :
    ((X64.abiOps k c mb).callBlock k c g' a d (RegAlloc.Live.liveIn lvo' g' 0) gf').map
        (renB X64.SI.ren symRen') =
      ((X64.abiOps k c mb).callBlock k c g a d (RegAlloc.Live.liveIn lvo g 0) gf).map
        (renB X64.SI.ren symRen) := by
  cases gf <;> cases gf' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at hg
  · rfl
  simp only [Sel.AbiOps.callBlock, hl, hg.1, hg.2]
  split
  · split <;> simp [Except.map, renB, X64.abiOps, X64.selOps, X64.SI.ren, Asm.Ref.ren, hs]
  · rfl

/-- On x64 under the standard convention, renaming leaves the block of a `ret` unchanged. -/
theorem x64_abiRet_ren (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (fn : Lin.Fn) (symRen : String → String) :
    (X64.abiRet k c mb P fn).map (renB X64.SI.ren symRen) = X64.abiRet k c mb P fn := by
  unfold X64.abiRet; split <;> simp [Except.map, renB]

/-- On x64, renaming leaves the block of a `ret` unchanged. -/
theorem x64_retBlock_ren (k c : Nat) (mb : Sel.Flags) (fn : Lin.Fn) (symRen : String → String) :
    ((X64.calls k c mb).retBlock k c fn).map (renB X64.SI.ren symRen) = (X64.calls k c mb).retBlock k c fn := by
  unfold Sel.CallOps.retBlock; split <;> simp [Except.map, renB, X64.selOps]

/-- On x64, the selected code of a renamed instruction of a renamed function, renamed by `symRen'`,
is the code its module selects from the arrays of its view, renamed by `symRen`, when the renamings
agree on the callees, the instruction's buffer and the data region. -/
theorem x64_selInstr_ren (k c : Nat) (mb : Sel.Flags) (H : CallAgree V P' lv lv' i i' renumbering fn)
    (n : String) {x : Instr} (hx : x ∈ fn.code) (pc : Nat) {symRen symRen' : String → String}
    (hfun : ∀ g a d, Instr.call g a d ∈ fn.code → symRen' (Sel.fnSym (renumbering g)) = symRen (Sel.fnSym g))
    (hdat : symRen' (Sel.dataSym i' pc) = symRen (Sel.dataSym i pc))
    (hmem : (∃ y, x = .base y) → symRen' Sel.memSym = symRen Sel.memSym) :
    (X64.selInstr k c mb (some lv') P' i' pc (fn.renN renumbering n) (x.ren renumbering)).map (renB X64.SI.ren symRen') =
      (X64.selInstrArr k c mb (some lv) (Sel.ticksOf V) V.funs.toArray V.frames V.retLens V i pc fn
        x).map (renB X64.SI.ren symRen) := by
  cases x with
  | call g a d =>
    simp only [X64.selInstr, X64.selInstrArr, Lin.Instr.ren, H.keep hx, List.getElem?_toArray]
    split
    · exact x64_abiCallBlock_ren k c mb a d (H.callee g a d hx).1 (H.liveIn_g hx) (hfun g a d hx)
    · exact x64_callBlock_ren k c mb a d _ (H.callee g a d hx).1 (H.liveIn_g hx) (hfun g a d hx)
  | ret =>
    simp only [X64.selInstr, X64.selInstrArr, Sel.jumpLabel, Lin.Instr.ren]
    split
    · erw [x64_abiRet_ren, x64_abiRet_ren]; simp only [X64.abiRet, H.abiSaveList_eq, abiW_renN]; rfl
    · simp only [x64_retBlock_ren]; rfl
  | ext s nr y as cs =>
    cases cs with
    | some _ => simp [X64.selInstr, X64.selInstrArr, Sel.jumpLabel, Lin.Instr.ren, Except.map]
    | none =>
    simp only [X64.selInstr, X64.selInstrArr, Sel.jumpLabel, Lin.Instr.ren]
    split <;> (try split) <;> (try split) <;>
      simp [Except.map, renB, X64.SI.ren, Asm.Ref.ren, hdat, X64.memAddrR]
  | jmp l | jz o l | jcmp cs l =>
    have h := fun s cs => brBlock_ren (X64.brOps k c) (ren := X64.SI.ren) (f := symRen) (fun _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ => rfl) s cs l
    have h' := fun s cs => brBlock_ren (X64.brOps k c) (ren := X64.SI.ren) (f := symRen') (fun _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ => rfl) s cs l
    simp only [X64.selInstr, X64.selInstrArr, Sel.jumpLabel, Sel.jumpSilentAt_eq H.self,
      Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
    first | rw [(h' _ [] ).2] | rw [(h' _ _).1]
    cases hs : (mb.jumps && Sel.jumpSilent fn.code pc l)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      first | rw [(h _ []).2] | rw [(h _ _).1]
    · rfl
  | base y =>
    simp [X64.selInstr, X64.selInstrArr, Sel.jumpLabel, Lin.Instr.ren, Except.map, renB,
      X64.SI.ren, Asm.Ref.ren, hmem ⟨y, rfl⟩]
  | _ =>
    simp only [X64.selInstr, X64.selInstrArr, Sel.jumpLabel, Lin.Instr.ren]
    all_goals (try split) <;> (try split) <;>
      simp [Except.map, renB]

/-- On arm64, the block of a call is the same after renaming for two callees with the same frame,
returned words and live set at the entry, when the renamings agree on the callees' names. -/
theorem a64_callBlock_ren (k c : Nat) {lvo lvo' : Option LiveSets} (mb far : Bool) {g g' : Nat}
    (a : List Flat.Operand) (d : Nat) (keep : Nat → Bool) {gf gf' : Option Lin.Fn}
    {symRen symRen' : String → String} (hg : gf'.map (fun f => (f.frame, f.ret.length)) =
      gf.map (fun f => (f.frame, f.ret.length)))
    (hl : RegAlloc.Live.liveIn lvo' g' 0 = RegAlloc.Live.liveIn lvo g 0)
    (hs : symRen' (Sel.fnSym g') = symRen (Sel.fnSym g)) :
    ((RegAlloc.A64Reg.calls k c mb far).callBlock k c g' a d keep (RegAlloc.Live.liveIn lvo' g' 0)
        gf').map (renB Asm.WSI.ren symRen') =
      ((RegAlloc.A64Reg.calls k c mb far).callBlock k c g a d keep (RegAlloc.Live.liveIn lvo g 0)
        gf).map (renB Asm.WSI.ren symRen) := by
  cases gf <;> cases gf' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at hg
  · rfl
  rename_i f f'
  simp only [Sel.CallOps.callBlock, hl, hg.1, hg.2]
  split
  · split <;> simp [Except.map, renB, Sel.CallOps.callIs, RegAlloc.A64Reg.calls,
      RegAlloc.A64Reg.selOps, Asm.WSI.ren, Asm.Ref.ren, hs]
  · rfl

/-- On arm64 under the standard convention, the block of a call is the same after renaming for two
callees with the same frame, returned words and live set at the entry, when the renamings agree on
the callees' names. -/
theorem a64_abiCallBlock_ren (k c : Nat) {lvo lvo' : Option LiveSets} (mb far : Bool) {g g' : Nat}
    (a : List Flat.Operand) (d : Nat) {gf gf' : Option Lin.Fn} {symRen symRen' : String → String}
    (hg : gf'.map (fun f => (f.frame, f.ret.length)) = gf.map (fun f => (f.frame, f.ret.length)))
    (hl : RegAlloc.Live.liveIn lvo' g' 0 = RegAlloc.Live.liveIn lvo g 0)
    (hs : symRen' (Sel.fnSym g') = symRen (Sel.fnSym g)) :
    ((RegAlloc.A64Reg.abiOps k c mb far).callBlock k c g' a d (RegAlloc.Live.liveIn lvo' g' 0) gf').map
        (renB Asm.WSI.ren symRen') =
      ((RegAlloc.A64Reg.abiOps k c mb far).callBlock k c g a d (RegAlloc.Live.liveIn lvo g 0) gf).map
        (renB Asm.WSI.ren symRen) := by
  cases gf <;> cases gf' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at hg
  · rfl
  simp only [Sel.AbiOps.callBlock, hl, hg.1, hg.2]
  split
  · split <;> simp [Except.map, renB, RegAlloc.A64Reg.abiOps, RegAlloc.A64Reg.selOps, Asm.WSI.ren,
      Asm.Ref.ren, hs]
  · rfl

/-- On arm64 under the standard convention, renaming leaves the block of a `ret` unchanged. -/
theorem a64_abiRet_ren (k c : Nat) (mb far : Bool) (P : Lin.Prog) (fn : Lin.Fn) (symRen : String → String) :
    (RegAlloc.A64Reg.abiRet k c mb far P fn).map (renB Asm.WSI.ren symRen) =
      RegAlloc.A64Reg.abiRet k c mb far P fn := by
  unfold RegAlloc.A64Reg.abiRet; split <;> simp [Except.map, renB]

/-- On arm64, renaming leaves the block of a `ret` unchanged. -/
theorem a64_retBlock_ren (k c : Nat) (mb far : Bool) (fn : Lin.Fn) (symRen : String → String) :
    ((RegAlloc.A64Reg.calls k c mb far).retBlock k c fn).map (renB Asm.WSI.ren symRen) =
      (RegAlloc.A64Reg.calls k c mb far).retBlock k c fn := by
  unfold Sel.CallOps.retBlock; split <;> simp [Except.map, renB, RegAlloc.A64Reg.selOps]

/-- On arm64, the selected code of a renamed instruction of a renamed function, renamed by
`symRen'`, is the code its module selects from the arrays of its view, renamed by `symRen`, when no
frame of `P'` is far and the renamings agree on the callees, the instruction's buffer and the data
region. -/
theorem a64_selInstr_ren (k c : Nat) (mb : Sel.Flags) (H : CallAgree V P' lv lv' i i' renumbering fn)
    (hfar : A64.farProg P' = false) (n : String) {x : Instr} (hx : x ∈ fn.code) (pc : Nat)
    {symRen symRen' : String → String}
    (hfun : ∀ g a d, Instr.call g a d ∈ fn.code → symRen' (Sel.fnSym (renumbering g)) = symRen (Sel.fnSym g))
    (hdat : symRen' (Sel.dataSym i' pc) = symRen (Sel.dataSym i pc))
    (hmem : (∃ y, x = .base y) → symRen' Sel.memSym = symRen Sel.memSym) :
    (RegAlloc.A64Reg.selInstr k c mb (some lv') P' i' pc (fn.renN renumbering n) (x.ren renumbering)).map
        (renB Asm.WSI.ren symRen') =
      (RegAlloc.A64Reg.selInstrArr k c mb (some lv) false (Sel.ticksOf V) V.funs.toArray V.frames
        V.retLens V i pc fn x).map (renB Asm.WSI.ren symRen) := by
  cases x with
  | call g a d =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Lin.Instr.ren, H.keep hx,
      List.getElem?_toArray, hfar]
    split
    · exact a64_abiCallBlock_ren k c mb false a d (H.callee g a d hx).1 (H.liveIn_g hx) (hfun g a d hx)
    · exact a64_callBlock_ren k c mb false a d _ (H.callee g a d hx).1 (H.liveIn_g hx) (hfun g a d hx)
  | ret =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Lin.Instr.ren, hfar]
    split
    · erw [a64_abiRet_ren, a64_abiRet_ren]
      simp only [RegAlloc.A64Reg.abiRet, H.abiSaveList_eq, leafRa_renN]; rfl
    · erw [a64_retBlock_ren, a64_retBlock_ren]
      simp only [Sel.CallOps.retBlock, RegAlloc.A64Reg.calls_leaf, leafRa_renN]; rfl
  | ext s nr y as cs =>
    cases cs with
    | some _ => simp [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel,
        Lin.Instr.ren, Except.map]
    | none =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel, Lin.Instr.ren]
    split <;> (try split) <;> simp [Except.map, renB, Asm.WSI.ren, Asm.Ref.ren, hdat,
      RegAlloc.A64Reg.memAddrR, A64.symAddr]
  | jmp l | jcmp cs l =>
    have h := fun s cs => brBlock_ren (RegAlloc.A64Reg.brOps k c) (ren := Asm.WSI.ren) (f := symRen)
      (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) s cs l
    have h' := fun s cs => brBlock_ren (RegAlloc.A64Reg.brOps k c) (ren := Asm.WSI.ren) (f := symRen')
      (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) s cs l
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel,
      Sel.jumpSilentAt_eq H.self, Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
    first | erw [(h' _ [] ).2] | erw [(h' _ _).1]
    cases hs : (mb.jumps && Sel.jumpSilent fn.code pc l)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      first | erw [(h _ []).2] | erw [(h _ _).1]
    · rfl
  | jz o l =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel,
      Sel.jumpSilentAt_eq H.self, Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
    split
    · rfl
    · try simp only [RegAlloc.A64Reg.selInstr]
      try split
      all_goals simp_all [Except.map, renB, Asm.WSI.ren, Asm.Ref.ren]
  | _ =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel,
      Lin.Instr.ren]
    all_goals (try split) <;> (try split) <;>
      simp [Except.map, renB, List.map_append, A64.symAddr,
        Asm.WSI.ren, Asm.Ref.ren, hmem]

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)

variable {A : Asm.Arch}

/-- The function `f` with every symbol renamed by `f`. -/
def renFn (ren : (String → String) → A.SInstr → A.SInstr) (symRen : String → String) (f : Asm.Fn A) :
    Asm.Fn A :=
  ⟨symRen f.name, f.entry.map (ren symRen), f.blocks.map (·.map (ren symRen))⟩

/-- Selected blocks and their data with every symbol renamed by `symRen`. -/
def renC (ren : (String → String) → A.SInstr → A.SInstr) (symRen : String → String)
    (r : List (List A.SInstr) × List (String × List UInt8)) :
    List (List A.SInstr) × List (String × List UInt8) :=
  (r.1.map (·.map (ren symRen)), r.2.map fun d => (symRen d.1, d.2))

/-- A selected function and its data with every symbol renamed by `symRen`. -/
def renS (ren : (String → String) → A.SInstr → A.SInstr) (symRen : String → String)
    (r : Asm.Fn A × List (String × List UInt8)) : Asm.Fn A × List (String × List UInt8) :=
  (renFn ren symRen r.1, r.2.map fun d => (symRen d.1, d.2))

variable {D D' : Sel.Selector A} {V P' : Lin.Prog} {i i' : Nat} {renumbering : Nat → Nat} {fn fn' : Lin.Fn}
  {ren : (String → String) → A.SInstr → A.SInstr} {symRen symRen' : String → String}

/-- Selecting a code list renamed by `renumbering` and renaming the result by `symRen'` gives the
selection of the code list renamed by `symRen`, when this holds of each instruction. -/
theorem selCode_ren
    (hins : ∀ pc x, x ∈ fn.code → (D'.instr P' i' pc fn' (x.ren renumbering)).map (renB ren symRen') =
      (D.instr V i pc fn x).map (renB ren symRen)) :
    ∀ (code : List Instr) (pc : Nat), (∀ x ∈ code, x ∈ fn.code) →
      (Sel.selCode D' P' i' fn' pc (code.map (Instr.ren renumbering))).map (renC ren symRen') =
        (Sel.selCode D V i fn pc code).map (renC ren symRen)
  | [], _, _ => rfl
  | x :: xs, pc, hsub => by
    have h1 := hins pc x (hsub x List.mem_cons_self)
    have h2 := selCode_ren hins xs (pc + 1) fun y hy => hsub y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, Sel.selCode]
    cases ha : D.instr V i pc fn x with
    | error e =>
      rw [ha] at h1
      cases hb : D'.instr P' i' pc fn' (x.ren renumbering) with
      | error e' => rw [hb] at h1; cases h1; rfl
      | ok r => rw [hb] at h1; cases h1
    | ok r =>
      rw [ha] at h1
      cases hb : D'.instr P' i' pc fn' (x.ren renumbering) with
      | error e' => rw [hb] at h1; cases h1
      | ok r' =>
        rw [hb] at h1
        simp only [Except.map, Except.ok.injEq] at h1
        cases hc : Sel.selCode D V i fn (pc + 1) xs with
        | error e =>
          rw [hc] at h2
          cases hd : Sel.selCode D' P' i' fn' (pc + 1) (xs.map (Instr.ren renumbering)) with
          | error e' => rw [hd] at h2; cases h2; rfl
          | ok q => rw [hd] at h2; cases h2
        | ok q =>
          rw [hc] at h2
          cases hd : Sel.selCode D' P' i' fn' (pc + 1) (xs.map (Instr.ren renumbering)) with
          | error e' => rw [hd] at h2; cases h2
          | ok q' =>
            rw [hd] at h2
            simp only [Except.map, Except.ok.injEq] at h2
            simp only [bind, Except.bind, pure, Except.pure, Except.map, Except.ok.injEq]
            simp only [renB, Prod.mk.injEq] at h1
            simp only [renC, Prod.mk.injEq] at h2
            simp [renC, h1.1, h1.2, h2.1, h2.2]

/-- When a function is selected, its copy renamed by `renumbering` is selected too, and the two
agree after renaming by `symRen'` and `symRen`, when this holds of each instruction, of the entry
sequence and of the function's name, and the selector accepts both functions alike. -/
theorem selFn_ren (n : String)
    (hins : ∀ pc x, x ∈ fn.code → (D'.instr P' i' pc (fn.renN renumbering n) (x.ren renumbering)).map (renB ren symRen') =
      (D.instr V i pc fn x).map (renB ren symRen))
    (hent : (D'.entry (fn.renN renumbering n)).map (ren symRen') = (D.entry fn).map (ren symRen))
    (hok : D'.fnOk (fn.renN renumbering n) = D.fnOk fn) (hname : symRen' (Sel.fnSym i') = symRen (Sel.fnSym i))
    {r : Asm.Fn A × List (String × List UInt8)} (h : Sel.selFn D V i fn = .ok r) :
    ∃ r', Sel.selFn D' P' i' (fn.renN renumbering n) = .ok r' ∧ renS ren symRen' r' = renS ren symRen r := by
  have hc := selCode_ren hins fn.code 0 fun _ h => h
  simp only [Sel.selFn, hok] at h ⊢
  split at h
  · rename_i hf
    simp only [hf, ↓reduceIte]
    obtain ⟨q, hq, h⟩ := Link.bind_ok h
    cases h
    rw [hq] at hc
    cases hb : Sel.selCode D' P' i' (fn.renN renumbering n) 0 (fn.code.map (Instr.ren renumbering)) with
    | error e' => rw [hb] at hc; cases hc
    | ok q' =>
      rw [hb] at hc
      simp only [Except.map, Except.ok.injEq, renC, Prod.mk.injEq] at hc
      refine ⟨(⟨Sel.fnSym i', D'.entry (fn.renN renumbering n), q'.1⟩, q'.2), ?_, ?_⟩
      · rw [show (fn.renN renumbering n).code = fn.code.map (Instr.ren renumbering) from rfl, hb]; rfl
      simp [renS, renFn, hc.1, hc.2, hent, hname]
  · cases h

end Millipede.Mod
