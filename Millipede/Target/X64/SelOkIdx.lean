module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's indexed loads and stores

`loadIdx_runs` and `storeIdx_runs` prove the indexed-access fields of `SelTarget.Patterns` using
`hoare_regPair`, `StraightRun.of_straight`, `finish_load`, and `finish_store` from `SelOkPieces`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (StraightBin)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

/-- The machine's address of an indexed operand is Lin's. -/
private theorem idx_addr {state : MachState} {b i : Reg} {x y : BitVec 64} {scale offset : Nat}
    (hb : state.regs b = some x) (hi : state.regs i = some y) :
    state.addr { base := b, disp := (offset : Int), index := some (i, scale) } =
      some (Lin.indexedAddr x y scale offset) := by
  simpa [MachState.IndexAccess.toMem, Lin.indexedAddr, effectiveAddr] using
    MachState.addr_index (state := state) ⟨b, i, scale, (offset : Int)⟩ hb hi

/-- Parameters of an indexed load, holding the access width, scale, offset, value, and code. This
is data. -/
public structure IdxLoadOp where
  /-- byte width of the load -/
  width : Width
  /-- log2 index scaling factor -/
  scale : Nat
  /-- byte displacement -/
  offset : Nat
  /-- loaded word -/
  value : BitVec 64
  /-- selected instruction sequence -/
  code : List Instr

/-- An indexed load puts the word it reads in the destination. -/
public theorem loadIdx_runs {site : PatSite} {inputs : BinInputs} {op : IdxLoadOp}
    (ready : PatBinReady site inputs)
    (selected :
      selectLoadIdx site.ctx site.dst op.width (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs)
          op.scale op.offset =
        .ok op.code)
    (loaded :
      loadWord 64 site.state.mem op.width.bytes
          (Lin.indexedAddr inputs.lhsVal inputs.rhsVal op.scale op.offset) =
        some op.value) :
    ∃ next, StraightBin site op.code op.value next := by
  have hok := disp_bind_ok selected
  simp only [pure, Except.pure, Except.ok.injEq] at hok
  obtain ⟨mid, r12, hvals⟩ := hoare_regPair ready.siteOk.body.defined ready.operands
  let x64 : BitVec 64 := inputs.lhsVal
  let y64 : BitVec 64 := inputs.rhsVal
  rw [← hok]
  exact
    finish_load (acc :=
      ⟨op.width, idxMem (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) op.scale op.offset,
        Lin.indexedAddr x64 y64 op.scale op.offset, op.value⟩)
      ⟨mid, ready.siteOk, r12, by
        simpa [idxMem] using idx_addr (x := x64) (y := y64) hvals.1 hvals.2, loaded⟩

/-- Parameters of an indexed store, holding width, scale, offset, source, value, code, and memory.
This is data. -/
public structure IdxStoreOp where
  /-- byte width of the store -/
  width : Width
  /-- log2 index scaling factor -/
  scale : Nat
  /-- byte displacement -/
  offset : Nat
  /-- value source operand -/
  src : Lin.Operand (Loc Reg)
  /-- stored word -/
  value : BitVec 64
  /-- selected instruction sequence -/
  code : List Instr
  /-- memory after the store -/
  mem : Memory

/-- Source operand and target memory preconditions for an indexed store. This is proof-only
evidence. -/
public structure IdxStoreReady (site : PatSite) (inputs : BinInputs) (op : IdxStoreOp) : Prop where
  /-- no byte in `site.state` is undefined -/
  defined : ∀ a, site.state.undef a = false
  /-- base and index operands are well-formed and hold their entry words -/
  ops : BinOperands site inputs
  /-- `op.src` is an accepted operand -/
  srcOk : target.OperandOk site.ctx.frame op.src
  /-- `op.src` holds `op.value` in `site.state` -/
  srcHeld : target.srcValue site.state (site.ctx.src op.src) = some op.value
  /-- storing `op.value` at `Lin.indexedAddr` yields `op.mem` -/
  stored :
    storeWord site.state.mem op.width.bytes
        (Lin.indexedAddr inputs.lhsVal inputs.rhsVal op.scale op.offset) op.value =
      some op.mem

/-- The non-register arm of `storeIdx_runs` computes `[base + index * 2^scale]` into `r11`, loads
`op.src` into `r10`, and stores through `[r11 + offset]`. -/
private theorem storeIdx_nonReg {site : PatSite} {inputs : BinInputs} {op : IdxStoreOp}
    (ready : IdxStoreReady site inputs op) :
    ∃ next,
      StorePatOut
        (((((toReg .r11 (site.ctx.src inputs.lhs)).code ++
                (toReg .r10 (site.ctx.src inputs.rhs)).code) ++
              [.lea .r11
                  (idxMem (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) op.scale 0)]) ++
            (toReg .r10 (site.ctx.src op.src)).code) ++
          [storeInstr op.width { base := .r11, disp := (op.offset : Int) }
              (toReg .r10 (site.ctx.src op.src)).reg])
        site.state op.mem next := by
  obtain ⟨m1, r12, hvals⟩ := hoare_regPair ready.defined ready.ops
  let x64 : BitVec 64 := inputs.lhsVal
  let y64 : BitVec 64 := inputs.rhsVal
  let addr : Nat := Lin.indexedAddr x64 y64 op.scale 0
  have haddr :
    m1.addr (idxMem (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) op.scale 0) =
      some addr := by
    simpa [idxMem, addr] using idx_addr (x := x64) (y := y64) (offset := 0) hvals.1 hvals.2
  have rLea :=
    StraightRun.of_straight (code :=
      [.lea .r11 (idxMem (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) op.scale 0)]) (rs :=
      [.r11]) (src := m1) (dst := { m1.setReg .r11 (BitVec.ofNat 64 addr) with rip := m1.rip }) rfl
      (by simp [straightExec, execPlain, haddr])
  have r123 :=
    (r12.append rLea).mono (fp2 := .ofRegs ([Reg.r11, Reg.r10] : List Reg))
      ⟨by decide, by simp [SelFootprint.append, SelFootprint.ofRegs]⟩
  have srcKept : target.srcValue _ (site.ctx.src op.src) = some op.value :=
    (r123.srcValue_kept _ ready.defined fun r e hm => by
          have hne := src_reg_ok ready.srcOk r e
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hne.2.2 h1
          · exact hne.2.1 (List.mem_singleton.mp h2)).trans
      ready.srcHeld
  obtain ⟨m3, r3, held3⟩ := hoare_toReg .r10 (by decide) (site.ctx.src op.src) _ srcKept
  have rAll :=
    (r123.append r3).mono (fp2 := .ofRegs ([Reg.r11, Reg.r10] : List Reg))
      ⟨by decide, by simp [SelFootprint.append, SelFootprint.ofRegs, SelFootprint.reg]⟩
  have r11Held : m3.regs .r11 = some (BitVec.ofNat 64 addr) :=
    (keptReg r3 .r11 (by decide)).trans (by simp [MachState.setReg])
  exact
    finish_store (acc :=
      ⟨op.width, { base := .r11, disp := (op.offset : Int) },
        Lin.indexedAddr x64 y64 op.scale op.offset, op.value⟩)
      ⟨m3, ready.defined, rAll, by
        simp [MachState.addr, r11Held, addr, Lin.indexedAddr, effectiveAddr, BitVec.toNat_add,
          Nat.add_mod_mod, Nat.mod_add_mod],
        held3, ready.stored⟩

/-- An indexed store writes the memory as Lin's does, and changes only scratch registers. -/
public theorem storeIdx_runs {site : PatSite} {inputs : BinInputs} {op : IdxStoreOp}
    (ready : IdxStoreReady site inputs op)
    (selected :
      selectStoreIdx site.ctx op.width (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) op.scale
          op.offset (site.ctx.src op.src) =
        .ok op.code) :
    ∃ next, StorePatOut op.code site.state op.mem next := by
  have hok := disp_bind_ok selected
  cases hsrc : site.ctx.src op.src with
  | loc spot =>
    cases spot with
    | reg r =>
      have srcIs : site.ctx.src op.src = .loc (.reg r) := hsrc
      simp only [srcIs, pure, Except.pure, Except.ok.injEq] at hok
      obtain ⟨m1, r12, hvals⟩ := hoare_regPair ready.defined ready.ops
      let x64 : BitVec 64 := inputs.lhsVal
      let y64 : BitVec 64 := inputs.rhsVal
      have ne := src_reg_ok ready.srcOk r srcIs
      have rHeld : m1.regs r = some op.value := by
        have hkept :=
          (r12.srcValue_kept (site.ctx.src op.src) ready.defined fun r' e hm => by
                rw [srcIs] at e
                cases e
                rcases List.mem_cons.mp hm with h1 | h2
                · exact ne.2.2 h1
                · exact ne.2.1 (List.mem_singleton.mp h2)).trans
            ready.srcHeld
        rw [srcIs] at hkept
        exact hkept
      rw [← hok]
      exact
        finish_store (acc :=
          ⟨op.width, idxMem (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) op.scale op.offset,
            Lin.indexedAddr x64 y64 op.scale op.offset, op.value⟩)
          ⟨m1, ready.defined, r12, by
            simpa [idxMem] using idx_addr (x := x64) (y := y64) hvals.1 hvals.2, rHeld,
            ready.stored⟩
    | slot _ =>
      simp only [hsrc, pure, Except.pure, Except.ok.injEq] at hok
      rw [← hok]
      simpa [hsrc] using storeIdx_nonReg ready
  | imm _ =>
    simp only [hsrc, pure, Except.pure, Except.ok.injEq] at hok
    rw [← hok]
    simpa [hsrc] using storeIdx_nonReg ready

end Millipede.X64.Sel
