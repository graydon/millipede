module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's indexed loads and stores

`loadIdx_runs` and `storeIdx_runs` prove the indexed-access fields of `SelTarget.Patterns` using
`hoare_regPair`, `finish_load`, and `finish_store` from `SelOkPieces`. Both bring the base into
`r11` and the index into `r10`; a load or register-source store accesses `[base + index * 2^scale
+ offset]` directly, while a non-register store computes `[base + index * 2^scale]` into `r11`
with `lea`, loads the value into `r10`, and stores through `[r11 + offset]`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

/-- The machine's address of an indexed operand is Lin's. -/
private theorem idx_addr {state : MachState} {b i : Reg} {x y : BitVec 64} {scale offset : Nat}
    (hb : state.regs b = some x) (hi : state.regs i = some y) :
    state.addr { base := b, disp := (offset : Int), index := some (i, scale) } =
      some (Lin.indexedAddr x y scale offset) := by
  have h := MachState.addr_index (state := state) ⟨b, i, scale, (offset : Int)⟩ hb hi
  simpa [MachState.IndexAccess.toMem, Lin.indexedAddr, effectiveAddr] using h

/-- Preconditions for `loadIdx_runs`. This is proof-only evidence. -/
public structure LoadIdxReady (site : PatSite) (dst : Loc Reg) (width : Width)
    (baseOp indexOp : Lin.Operand (Loc Reg)) (scale offset : Nat) (code : List Instr)
    (x y value : BitVec 64) : Prop where
  /-- `site.dst` is the spot of `dst` -/
  dstEq : site.dst = site.ctx.spot dst
  /-- `selectLoadIdx` succeeded with `code` -/
  selected :
    selectLoadIdx site.ctx (site.ctx.spot dst) width (site.ctx.src baseOp) (site.ctx.src indexOp)
        scale offset =
      .ok code
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `dst` is an accepted location -/
  locOk : target.LocOk site.ctx.frame dst
  /-- `baseOp` is an accepted operand -/
  baseOk : target.OperandOk site.ctx.frame baseOp
  /-- `indexOp` is an accepted operand -/
  indexOk : target.OperandOk site.ctx.frame indexOp
  /-- `baseOp` holds `x` -/
  baseHeld : target.srcValue site.state (site.ctx.src baseOp) = some x
  /-- `indexOp` holds `y` -/
  indexHeld : target.srcValue site.state (site.ctx.src indexOp) = some y
  /-- reading `width` bytes at `Lin.indexedAddr x y scale offset` yields `value` -/
  loaded : loadWord 64 site.state.mem width.bytes (Lin.indexedAddr x y scale offset) = some value

/-- An indexed load puts the word it reads in the destination. -/
public theorem loadIdx_runs {site : PatSite} {dst : Loc Reg} {width : Width}
    {baseOp indexOp : Lin.Operand (Loc Reg)} {code : List Instr} :
    ∀ {scale offset : Nat} {x y value : BitVec 64},
      LoadIdxReady site dst width baseOp indexOp scale offset code x y value →
        ∃ next, StraightPatOut site code value site.state next := by
  intro scale offset x y value ready
  have selected := ready.selected
  simp only [selectLoadIdx, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  have hcode :
    code =
      (((toReg .r11 (site.ctx.src baseOp)).code ++ (toReg .r10 (site.ctx.src indexOp)).code) ++
          [loadInstr width (resultReg site.dst)
              (idxMem (site.ctx.src baseOp) (site.ctx.src indexOp) scale offset)]) ++
        moveTo site.dst (.loc (.reg (resultReg site.dst))) := by
    rw [← selected, ready.dstEq]
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact dstOk_spot ready.locOk
  obtain ⟨mid, r12, hvals⟩ :=
    hoare_regPair (site.ctx.src baseOp) (site.ctx.src indexOp) site.state
      ⟨ready.body.defined, ready.baseHeld, ready.indexHeld, fun r e =>
        e.elim (fun e => (src_reg_ok ready.baseOk r e).2)
          (fun e => (src_reg_ok ready.indexOk r e).2)⟩
  rw [hcode]
  exact
    finish_load
      ⟨ready.body, dstOk, r12, fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact .inr rfl
        · rw [List.mem_singleton.mp hr]
          exact .inl rfl,
        by simpa [idxMem] using idx_addr hvals.1 hvals.2, ready.loaded⟩

/-- Preconditions for `storeIdx_nonReg` after loading `baseOp` and `indexOp`. This is proof-only
evidence. -/
private structure StoreIdxNonRegReady (ctx : SelCtx) (state m1 : MachState) (width : Width)
    (mem : Memory) (x y value : BitVec 64) (baseOp indexOp src : Lin.Operand (Loc Reg))
    (scale offset : Nat) : Prop where
  /-- no byte in `state` is undefined -/
  defined : ∀ a, state.undef a = false
  /-- `src` is an accepted operand -/
  srcOk : target.OperandOk ctx.frame src
  /-- `src` holds `value` -/
  srcHeld : target.srcValue state (ctx.src src) = some value
  /-- storing `value` at `Lin.indexedAddr x y scale offset` yields `mem` -/
  stored : storeWord state.mem width.bytes (Lin.indexedAddr x y scale offset) value = some mem
  /-- `baseOp` and `indexOp` were loaded into `r11` and `r10` -/
  run :
    StraightRun target ((toReg .r11 (ctx.src baseOp)).code ++ (toReg .r10 (ctx.src indexOp)).code)
      (.ofRegs [.r11, .r10]) state m1
  /-- the loaded registers hold `x` and `y` in `m1` -/
  vals :
    m1.regs (toReg .r11 (ctx.src baseOp)).reg = some x ∧
      m1.regs (toReg .r10 (ctx.src indexOp)).reg = some y

/-- Non-register arm of `storeIdx_runs`: computes `[base + index * 2^scale]` into `r11`, loads
`src` into `r10`, and stores through `[r11 + offset]`. -/
private theorem storeIdx_nonReg {ctx : SelCtx} {state m1 : MachState} {width : Width}
    {mem : Memory} :
    ∀ {x y value : BitVec 64} {baseOp indexOp src : Lin.Operand (Loc Reg)} {scale offset : Nat},
      StoreIdxNonRegReady ctx state m1 width mem x y value baseOp indexOp src scale offset →
        ∃ next,
          StorePatOut
            (((((toReg .r11 (ctx.src baseOp)).code ++ (toReg .r10 (ctx.src indexOp)).code) ++
                  [.lea .r11 (idxMem (ctx.src baseOp) (ctx.src indexOp) scale 0)]) ++
                (toReg .r10 (ctx.src src)).code) ++
              [storeInstr width { base := .r11, disp := (offset : Int) }
                  (toReg .r10 (ctx.src src)).reg])
            state mem next := by
  intro x y value baseOp indexOp src scale offset ready
  let addr : Nat := Lin.indexedAddr x y scale 0
  have rLea :=
    StraightRun.setReg (instr := .lea .r11 (idxMem (ctx.src baseOp) (ctx.src indexOp) scale 0))
      (r := .r11) (val := BitVec.ofNat 64 addr) (fl := m1.flags) (state := m1)
      ⟨by simp [keepsRsp], by
        simp [execPlain,
          show m1.addr (idxMem (ctx.src baseOp) (ctx.src indexOp) scale 0) = some addr from by
              simpa [idxMem] using idx_addr (offset := 0) ready.vals.1 ready.vals.2]
        rfl⟩
  have r123 :=
    (ready.run.append rLea).mono (fp2 := .ofRegs [Reg.r11, Reg.r10])
      ⟨fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · exact h1
        · rw [List.mem_singleton.mp h2]
          exact List.mem_cons_self ..,
        by simp [SelFootprint.append, SelFootprint.ofRegs, SelFootprint.reg]⟩
  have srcKept : target.srcValue _ (ctx.src src) = some value :=
    (r123.srcValue_kept _ ready.defined fun r e hm => by
          have hne := src_reg_ok ready.srcOk r e
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hne.2.2 h1
          · exact hne.2.1 (List.mem_singleton.mp h2)).trans
      ready.srcHeld
  obtain ⟨m3, r3, held3⟩ := hoare_toReg .r10 (by decide) (ctx.src src) _ srcKept
  have rAll :=
    (r123.append r3).mono (fp2 := .ofRegs [Reg.r11, Reg.r10])
      ⟨fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · exact h1
        · rw [List.mem_singleton.mp h2]
          exact List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [SelFootprint.append, SelFootprint.ofRegs, SelFootprint.reg]⟩
  have r11Held : m3.regs .r11 = some (BitVec.ofNat 64 addr) :=
    (keptReg r3 .r11 (by decide)).trans (by simp [MachState.setReg])
  exact
    finish_store (addrMem := { base := .r11, disp := (offset : Int) })
      ⟨ready.defined, rAll, fun r' hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact r10_r11_scratch.2
        · rw [List.mem_singleton.mp hr]
          exact r10_r11_scratch.1,
        by
        simp [MachState.addr, r11Held, addr, Lin.indexedAddr, effectiveAddr, BitVec.toNat_add,
          Nat.add_mod_mod, Nat.mod_add_mod],
        held3, ready.stored⟩

/-- Preconditions for `storeIdx_runs`. This is proof-only evidence. -/
public structure StoreIdxReady (ctx : SelCtx) (state : MachState) (width : Width)
    (base x y value : BitVec 64) (baseOp indexOp src : Lin.Operand (Loc Reg)) (scale offset : Nat)
    (code : List Instr) (mem : Memory) : Prop where
  /-- `selectStoreIdx` succeeded with `code` -/
  selected :
    selectStoreIdx ctx width (ctx.src baseOp) (ctx.src indexOp) scale offset (ctx.src src) =
      .ok code
  /-- `state` lies in the body of the frame -/
  body : target.InBody base ctx.frame.stackBytes state
  /-- `baseOp` is an accepted operand -/
  baseOk : target.OperandOk ctx.frame baseOp
  /-- `indexOp` is an accepted operand -/
  indexOk : target.OperandOk ctx.frame indexOp
  /-- `src` is an accepted operand -/
  srcOk : target.OperandOk ctx.frame src
  /-- `baseOp` holds `x` -/
  baseHeld : target.srcValue state (ctx.src baseOp) = some x
  /-- `indexOp` holds `y` -/
  indexHeld : target.srcValue state (ctx.src indexOp) = some y
  /-- `src` holds `value` -/
  srcHeld : target.srcValue state (ctx.src src) = some value
  /-- storing `value` at `Lin.indexedAddr x y scale offset` yields `mem` -/
  stored : storeWord state.mem width.bytes (Lin.indexedAddr x y scale offset) value = some mem

/-- An indexed store writes the memory as Lin's does, and changes only scratch registers. -/
public theorem storeIdx_runs {ctx : SelCtx} {state : MachState} {width : Width} {code : List Instr}
    {mem : Memory} :
    ∀ {base x y value : BitVec 64} {baseOp indexOp src : Lin.Operand (Loc Reg)}
      {scale offset : Nat},
      StoreIdxReady ctx state width base x y value baseOp indexOp src scale offset code mem →
        ∃ next, StorePatOut code state mem next := by
  intro base x y value baseOp indexOp src scale offset ready
  have selected := ready.selected
  simp only [selectStoreIdx, bind, Except.bind, pure, Except.pure] at selected
  split at selected
  · simp only [reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  obtain ⟨m1, r12, hvals⟩ :=
    hoare_regPair (ctx.src baseOp) (ctx.src indexOp) state
      ⟨ready.body.defined, ready.baseHeld, ready.indexHeld, fun r e =>
        e.elim (fun e => (src_reg_ok ready.baseOk r e).2)
          (fun e => (src_reg_ok ready.indexOk r e).2)⟩
  split at selected
  · rename_i r srcIs
    simp only [Except.ok.injEq] at selected
    have ne := src_reg_ok ready.srcOk r srcIs
    have rHeld : m1.regs r = some value := by
      have hkept :=
        (r12.srcValue_kept (ctx.src src) ready.body.defined fun r' e hm => by
              rw [srcIs] at e
              cases e
              rcases List.mem_cons.mp hm with h1 | h2
              · exact ne.2.2 h1
              · exact ne.2.1 (List.mem_singleton.mp h2)).trans
          ready.srcHeld
      simpa [srcIs, SelTarget.srcValue, SelTarget.spotValue, target] using hkept
    rw [← selected]
    exact
      finish_store
        ⟨ready.body.defined, r12, fun r' hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact r10_r11_scratch.2
          · rw [List.mem_singleton.mp hr]
            exact r10_r11_scratch.1,
          by simpa [idxMem] using idx_addr hvals.1 hvals.2, rHeld, ready.stored⟩
  · simp only [Except.ok.injEq] at selected
    rw [← selected]
    exact storeIdx_nonReg ⟨ready.body.defined, ready.srcOk, ready.srcHeld, ready.stored, r12, hvals⟩

end Millipede.X64.Sel
