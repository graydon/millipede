module

public import Millipede.Link.OpenLin
public import Millipede.Link.X64Call

@[expose] public section

/-!
# A call by symbol, as a case of the backend's simulation

A module calls a function of another module through the function's symbol, and the callee meets
the x64 contract. In the module's open semantics the call is one step that runs the callee's
meaning. `CallSym.Statement` states the backend's simulation case for that step: from a machine
state related to the Lin state at the call, the call block and the callee run to a state related
to the open semantics' next state, within the call block's instructions plus the callee's bound,
with the stack pointer within the module's open stack bound throughout.

A Lin call passes one word for each location of the callee's frame that it reads at its entry, and
the allocator pins the contract's argument word `j` to the location `k + x64Args[j]`, whose
register is the System V register of that word. `argWords` picks the contract's argument words out
of the Lin call's words in that way. A word that the callee does not read is the caller's region
base instead, because the call block does not move it and the caller's region is memory the
callee may be given. The callee enters the open semantics as `Export.imp`, which
takes the contract's meaning of those words, its instruction bound as the cost, and its stack
rounded up to whole words as the stack. The statement asks of each callee, in `ImpOk`, what
the caller's relation needs to survive the call. The callee's symbol is the one the call block
names, its results fit the result registers and number the Lin function's returned words, the
locations of the argument words it reads are live at its entry, its meaning and its bound read only
the bytes it owns, and its meaning leaves every other byte as it was. The bytes the callee owns lie
in the caller's data region and its low ranges end there, so the import's bound is the same at the
machine's entry of the call and at the Lin state, and the statement charges it at the Lin state, as
the open semantics does.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- The region base of a call of signature `sg` with argument words `vs`, by a caller whose region
base is `D`: the argument word the signature names, or `D` when the base is in `r15`, which the
caller keeps. -/
def Sig.baseOfArgs (sg : Sig) (D : UInt64) (vs : List UInt64) : UInt64 :=
  match sg.base with
  | .r15 => D
  | .arg i => vs.getD i 0

/-- The contract's argument words of a call of signature `sg` whose Lin argument words are `vs`, by
a caller with region base `D` and `k` preserved register locations. Word `j` is the Lin word for
location `k + x64Args[j]`, where the allocator pins argument word `j`, when the callee reads it,
and `D` when it does not. -/
def argWords (k : Nat) (sg : Sig) (D : UInt64) (vs : List UInt64) : List UInt64 :=
  (List.range sg.args).map fun j => if sg.reads j then vs.getD (k + Compile.x64Args.getD j 0) 0 else D

theorem argWords_length (k : Nat) (sg : Sig) (D : UInt64) (vs : List UInt64) :
    (argWords k sg D vs).length = sg.args := by
  simp [argWords]

theorem argWords_getElem {k : Nat} {sg : Sig} {D : UInt64} {vs : List UInt64} {j : Nat}
    (h : j < (argWords k sg D vs).length) :
    (argWords k sg D vs)[j] = if sg.reads j then vs.getD (k + Compile.x64Args.getD j 0) 0 else D := by
  simp [argWords]

/-- The import that an export of another module is in the open semantics of a module with `k`
preserved register locations: its meaning of the contract's argument words, its contract's bound on
instructions less the part `over` that the caller's budget pays as its cost, and its contract's
stack rounded up to whole words, one word at least, as its stack. The contract's stack counts the
return address, as a Lin activation's stack does, and the rounding makes the open bound of every
function a whole number of words, which a compiled export declares as its own stack. The meaning,
the bound and the precondition read the region base where the contract does. For a compiled export
the cost is the clock of the export's own open call, so the open clock counts the ticks of every
call, as the source's clock does. -/
def Export.imp (k : Nat) (e : Export) : Imp :=
  ⟨fun oracle D vs => e.mean oracle (e.sig.baseOfArgs D (argWords k e.sig D vs)) (argWords k e.sig D vs),
    fun oracle D vs h w => e.sig.cost oracle (e.sig.baseOfArgs D (argWords k e.sig D vs))
      (argWords k e.sig D vs) h w - e.over, 8 * ((e.sig.stack - 1) / 8 + 1),
    fun oracle D vs h w => e.sig.pre oracle (e.sig.baseOfArgs D (argWords k e.sig D vs))
      (argWords k e.sig D vs) h w⟩

/-- The stack of an import is a whole number of words. -/
theorem Export.imp_stack_dvd (k : Nat) (e : Export) : 8 ∣ (e.imp k).stack := ⟨_, rfl⟩

/-- The x64 open bound of every function of a module whose own functions call no C function is a
whole number of words, when the stack of each import is. -/
theorem needsOpen_dvd (k c : Nat) {I : List Imp} {P : Lin.Prog} (hI : ∀ im ∈ I, 8 ∣ im.stack)
    (hcs : ∀ fn ∈ P.funs.drop I.length, ∀ ins ∈ fn.code, ins.cStack = 0) (g : Nat) :
    8 ∣ (needsOpen (Millipede.X64.frameModel.words k c) I P).getD g 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : (needsOpen (Millipede.X64.frameModel.words k c) I P)[g]? with
  | none => exact Nat.dvd_zero 8
  | some x =>
    exact needsFrom_dvd _ (fun _ => ⟨_, rfl⟩) _ _
      (fun f hf ins hi => by rw [hcs f hf ins hi]; exact Nat.dvd_zero 8)
      (fun y hy => by
        obtain ⟨im, him, rfl⟩ := List.mem_map.1 hy
        exact hI im him)
      x (List.mem_of_getElem? hx)

/-- The x64 open bound of a function of a module that is not an import is one word or more, and a
whole number of words when the module's own functions call no C function and each import's stack
is a whole number of words, because the function's frame holds at least the return address. -/
theorem needsOpen_words (k c : Nat) {I : List Imp} {P : Lin.Prog} (hI : ∀ im ∈ I, 8 ∣ im.stack)
    (hcs : ∀ fn ∈ P.funs.drop I.length, ∀ ins ∈ fn.code, ins.cStack = 0) {g : Nat} {fn : Lin.Fn}
    (hle : I.length ≤ g) (hg : P.funs[g]? = some fn) :
    ∃ w, (needsOpen (Millipede.X64.frameModel.words k c) I P).getD g 0 = 8 * (w + 1) := by
  obtain ⟨w, hw⟩ := needsOpen_dvd k c hI hcs g
  have hge : 8 ≤ (needsOpen (Millipede.X64.frameModel.words k c) I P).getD g 0 := by
    rw [List.getD_eq_getElem?_getD, needsOpen_get _ hle hg, Option.getD_some, Lin.fnNeed]
    have : 8 ≤ (Millipede.X64.frameModel.words k c).frame fn.frame := by
      simp only [Millipede.X64.frameModel, FrameModel.words]; omega
    omega
  exact ⟨w - 1, by omega⟩

/-- The meaning and the bound of export `e`, called with its number of argument words, read only
the bytes it owns, and its meaning writes only those. -/
def Export.OnOwned (e : Export) : Prop :=
  ∀ oracle b (vs : List UInt64) (h h' : Flat.Heap) w, vs.length = e.sig.args →
    (∀ y, e.sig.Owned b vs y → h y = h' y) →
    (e.mean oracle b vs h w).rets = (e.mean oracle b vs h' w).rets ∧
    (e.mean oracle b vs h w).world = (e.mean oracle b vs h' w).world ∧
    (∀ y, e.sig.Owned b vs y → (e.mean oracle b vs h w).bytes y = (e.mean oracle b vs h' w).bytes y) ∧
    e.sig.cost oracle b vs h w = e.sig.cost oracle b vs h' w

/-- The precondition of export `e`, called with its number of argument words, reads only the bytes
it owns. -/
def Export.PreOnOwned (e : Export) : Prop :=
  ∀ oracle b (vs : List UInt64) (h h' : Flat.Heap) w, vs.length = e.sig.args →
    (∀ y, e.sig.Owned b vs y → h y = h' y) → (e.sig.pre oracle b vs h w ↔ e.sig.pre oracle b vs h' w)

/-- The meaning of export `e` leaves every byte it does not own as it was. -/
def Export.Keeps (e : Export) : Prop :=
  ∀ oracle b vs (h : Flat.Heap) w y, ¬ e.sig.Owned b vs y → (e.mean oracle b vs h w).bytes y = h y

/-- A call of export `e` with region base `B` uses memory inside the data region of `M` bytes at
`D`: every byte the callee owns, whatever its argument words, lies in the region, and every range
that it places below its stack ends within the region. -/
def Export.InRegion (e : Export) (D : UInt64) (M : Nat) (B : UInt64) : Prop :=
  (∀ vs y, e.sig.Owned B vs y → Lin.inDataN D M y 1 = true) ∧
    ∀ r ∈ e.sig.low B, r.1.toNat + r.2 ≤ D.toNat + M

/-- Export `e` can stand for function `g` of the selected module `P`, whose stack region starts at
`lo`, with `k` preserved register locations, under the symbol assignment `symTab`, in memories that
satisfy `Ctx`. -/
structure ImpOk (P : Lin.Prog) (lf : RegAlloc.LiveFn) (symTab : String → Option UInt64) (Ctx : Memory → Prop)
    (lo k g : Nat) (e : Export) : Prop where
  /-- the symbol that the call block of `g` names is the address of code that meets `e`'s contract
  -/
  holds : ∃ a, symTab (Sel.fnSym g) = some a ∧ Spec Ctx e.sig a e.mean
  fits : e.sig.Fits
  /-- the callee takes the region base as its last argument word, as the compiler passes it -/
  pos : 0 < e.sig.args
  base : e.sig.base = .arg (e.sig.args - 1)
  rets : ∃ gf, P.funs[g]? = some gf ∧ gf.ret.length = e.sig.rets
  /-- the location of each argument word that the callee reads is live at `g`'s entry, so the call
  block moves the word into its register: a module's view gives an import the entry live set of
  its signature, which holds the pinned locations of the words the callee reads -/
  reads : ∀ j, j < e.sig.args → e.sig.reads j = true →
    RegAlloc.Live.liveIn (lf.live P) g 0 (k + Compile.x64Args.getD j 0) = true
  onOwned : e.OnOwned
  /-- the precondition reads only the bytes the callee owns, so a call that meets it at the Lin
  state meets it at the machine's entry of the call -/
  preOnOwned : e.PreOnOwned
  keeps : e.Keeps
  /-- the part of the bound that the caller's budget pays is within the bound, as a compiled
  export's bound is its open clock plus that part -/
  overLe : ∀ oracle b vs h w, e.over ≤ e.sig.cost oracle b vs h w


/-! ## Runs and stack arithmetic -/

/-- A run reaches its end state also in as many steps as its clock advanced, since a step that
does not advance the clock is a halted state's stutter. -/
theorem run_trim {oracle : Oracle} : ∀ (n : Nat) (t : Millipede.X64.M.State) (t' : Millipede.X64.M.State),
    Millipede.X64.M.run oracle t n = some t' →
      t.2 ≤ t'.2 ∧ t'.2 ≤ t.2 + n ∧ Millipede.X64.M.run oracle t (t'.2 - t.2) = some t'
  | 0, t, t', h => by cases h; simp
  | n + 1, t, t', h => by
    change (Millipede.X64.M.step oracle t).bind (fun x => Millipede.X64.M.run oracle x n) = _ at h
    by_cases hh : t.1.world.halted = true
    · have e1 : Millipede.X64.M.step oracle t = some t := by simp [Millipede.X64.M, Asm.msem, hh]
      simp only [e1, Option.bind_some] at h
      obtain ⟨h1, h2, h3⟩ := run_trim n t t' h
      exact ⟨h1, by omega, h3⟩
    · cases hs : Isa.step Millipede.X64.isa (Millipede.X64.linux.trap oracle) t.1 with
      | none =>
        have e : Millipede.X64.M.step oracle t = none := by simp [Millipede.X64.M, Asm.msem, hh, hs]
        simp [e] at h
      | some x' =>
        have e1 : Millipede.X64.M.step oracle t = some (x', t.2 + 1) := by
          simp [Millipede.X64.M, Asm.msem, hh, hs]
        simp only [e1] at h
        obtain ⟨h1, h2, h3⟩ := run_trim n _ t' h
        refine ⟨by simp at h1; omega, by simp at h2; omega, ?_⟩
        rw [show t'.2 - t.2 = (t'.2 - (t.2 + 1)) + 1 by simp at h1; omega]
        change (Millipede.X64.M.step oracle t).bind (fun x => Millipede.X64.M.run oracle x _) = _
        rw [e1]; exact h3

/-- The distance from `x` to `z` is at most the distance from `x` to `y` plus that from `y` to
`z`, in wrapping 64-bit arithmetic. -/
theorem toNat_sub_le (x y z : UInt64) : (x - z).toNat ≤ (x - y).toNat + (y - z).toNat := by
  have e : x - z = (x - y) + (y - z) := by grind
  rw [e, UInt64.toNat_add]
  exact Nat.mod_le _ _

/-- An address in a range that does not wrap is the range's start plus its offset. -/
theorem toNat_inRange {b a : UInt64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) (h : Memory.InRange b n a) :
    a.toNat = b.toNat + (a - b).toNat := by
  unfold Memory.InRange at h
  rw [UInt64.toNat_sub] at h ⊢
  have := a.toNat_lt; have := b.toNat_lt
  omega

theorem eq_ofNat {a : UInt64} {x : Nat} (h : a.toNat = x) : a = UInt64.ofNat x := by
  subst h; simp

theorem wa_toNat {lo i : Nat} (h : lo + 8 * i < 2 ^ 64) : (Sel.wa lo i).toNat = lo + 8 * i := by
  simp [Sel.wa, Nat.mod_eq_of_lt h]

/-- The bytes of a range that starts at offset `i₀` of the stack region and ends inside it are
readable and writable. -/
theorem region_inRange {m : Memory} {lo N : Nat} (hR : Sel.Region m lo N) {b a : UInt64} {n i₀ : Nat}
    (hb : b.toNat = lo + i₀) (hn : i₀ + n ≤ 8 * N) (h : Memory.InRange b n a) :
    m.readable a = true ∧ m.writable a = true := by
  have htop := hR.top
  have ha := toNat_inRange (by omega) h
  have hlt : (a - b).toNat < n := h
  rw [eq_ofNat (a := a) (x := lo + (i₀ + (a - b).toNat)) (by omega)]
  exact hR.rw _ (by omega)

theorem bytesFrom_congr {m m' : Memory} : ∀ (n : Nat) (a : UInt64),
    (∀ i, i < n → m'.bytes (a + UInt64.ofNat i) = m.bytes (a + UInt64.ofNat i)) →
    Sel.bytesFrom m' a n = Sel.bytesFrom m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [Sel.bytesFrom]
    have h0 := h 0 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
    rw [h0]; congr 1
    exact bytesFrom_congr n (a + 1) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_comm _ 1,
        ← UInt64.add_assoc] at this

/-- A stack word whose eight bytes are unchanged is unchanged. -/
theorem word_congr {m m' : Memory} {lo q : Nat}
    (h : ∀ i, i < 8 → m'.bytes (Sel.wa lo q + UInt64.ofNat i) = m.bytes (Sel.wa lo q + UInt64.ofNat i)) :
    Sel.word m' lo q = Sel.word m lo q := by
  unfold Sel.word; rw [bytesFrom_congr 8 _ h]

theorem preg_ne_creg (y x : Nat) : Millipede.X64.preg y ≠ Millipede.X64.creg x := by
  unfold Millipede.X64.preg Millipede.X64.creg; split <;> split <;> decide

theorem preg_ne_rax (y : Nat) : Millipede.X64.preg y ≠ .rax := by
  unfold Millipede.X64.preg; split <;> decide

theorem preg_ne_rsp (y : Nat) : Millipede.X64.preg y ≠ .rsp := by
  unfold Millipede.X64.preg; split <;> decide

theorem preg_mem_saved {y : Nat} (h : y < 6) : Millipede.X64.preg y ∈ savedRegs := by
  match y, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide

/-- The simulation case of a call by symbol on x64 under the standard convention, for a module `P`
whose first functions are the imports `es`, selected into `AP` with any live sets `lf` that the
checker accepts against `P`, such as those a module's compile computes from its imports' signatures,
and with any bottom activation `bt`. The stack region has room for the module's open bound below its
top, and each import can stand for its function. From a machine state related to a Lin state at a
call of an import, with `rsp` a multiple of 16 as `X64.abi_align` proves of every call of a compiled
program, with the bytes the import owns inside the data region, with the call meeting the import's
precondition, and with the open stack, the stack of the import included, within the open bound, the
following holds. The machine runs at least one instruction, and at most the call's instruction
count, the result moves of the import's words and the import's bound less the entry sequence and
save stores of a callee with the import's frame, which the call's count includes, to a state related
to the open semantics' next Lin state up to dead locations, where the import's meaning returned the
callee's number of words, or both have halted with one world. A call that halts runs no result
moves, so its instructions are within the same bound less those moves. The import's bound is its
cost in the open semantics plus the part `over` that the caller's budget pays. Every machine state
of the run has its stack pointer within the open bound below the stack top. -/
def CallSym.Statement : Prop :=
  ∀ (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (AP : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (es : List Export)
    (bt : Sel.Bottom) (lf : RegAlloc.LiveFn),
    mb.abi = true → Millipede.X64.KC k c → Stable Ctx → Millipede.X64.SelectedWith k c mb lf P AP →
    P.Wf →
    let C := Millipede.X64.conv k c mb {} bt lf
    let D := C.base symTab
    let I := es.map (Export.imp k)
    (needsOpen C.frameModel I P).getD (C.root P) 0 ≤ 8 * N →
    (∀ g e, es[g]? = some e → ImpOk P lf symTab Ctx lo k g e) →
    ∀ (oracle : Oracle) (costModel : CostModel) (s s' : Lin.State) (m : MState Regs) (t : Nat) (fn : Lin.Fn)
      (f : Asm.Fn Millipede.X64.arch) (a : UInt64) (j g : Nat) (args : List Flat.Operand) (d : Nat)
      (e : Export),
      Ctx m.mem → Sel.MatchAt C P AP symTab lo N s m fn f a j → (m.regs.gpr .rsp).toNat % 16 = 0 →
      fn.code[s.pc]? = some (.call g args d) → es[g]? = some e →
      e.InRegion D P.mem (e.sig.baseOfArgs D (argWords k e.sig D (args.map (Flat.Operand.eval s.frame)))) →
      (e.imp k).pre oracle D (args.map (Flat.Operand.eval s.frame)) s.mem s.world →
      odepth C.frameModel P I s ≤ (needsOpen C.frameModel I P).getD (C.root P) 0 →
      ostep costModel D P I oracle s = some s' →
      ∃ n m', (Sel.M (A := Millipede.X64.arch) Millipede.X64.linux).run oracle (m, t) n = some (m', t + n) ∧
        0 < n ∧ n + (1 + min k (Sel.calleeFrame P g)) ≤
          (Millipede.X64.counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) +
          Sel.CallOps.resFuel e.sig.rets +
          (e.imp k).cost oracle D (args.map (Flat.Operand.eval s.frame)) s.mem s.world + e.over ∧
        ((∃ s'', (C.flex P).R s' s'' ∧
            ∃ fn' f' a' j', Sel.MatchAt C P AP symTab lo N s'' m' fn' f' a' j') ∧
          ((e.imp k).mean oracle D (args.map (Flat.Operand.eval s.frame)) s.mem s.world).rets.length =
            e.sig.rets ∨
          (s'.world.halted = true ∧ m'.world = s'.world ∧
            n + (1 + min k (Sel.calleeFrame P g)) ≤
              (Millipede.X64.counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) +
              (e.imp k).cost oracle D (args.map (Flat.Operand.eval s.frame)) s.mem s.world + e.over)) ∧
        Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
          (fun x : MState Regs => (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
            (needsOpen C.frameModel I P).getD (C.root P) 0) (m, t) n

open Millipede.X64 in
/-- `CallSym.Statement` holds. -/
theorem callSym : CallSym.Statement := by
  intro k c mb P AP symTab lo N Ctx es bt lf ha hk hCtx hsel hwf C D I hNB hImp
  intro oracle costModel s s' m t fn f a j g args d e hc hM hal16 hi he hreg hpreL hdep hstep
  generalize hB : e.sig.baseOfArgs D (argWords k e.sig D (args.map (Flat.Operand.eval s.frame))) = B
    at hreg
  have hL := abiOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf) (P := P)
    (ms := Sel.fnSym P.main) ha
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk hsel.base
  have hE := selOps_extP (k := k) (c := c) (mb := mb) (bt := bt) (lf := lf) (lvo := lf.live P)
    (ms := Sel.fnSym P.main) (Ps := P) hk platOk_linux
  have hsel' := hsel.sel
  have hok := hImp g e he
  -- the open step
  have himp : impAt P I s = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn, g, hM.hfn, hi, by simp [I, he]⟩
  simp only [ostep, hM.run, Bool.false_eq_true, ite_false, himp, Option.some.injEq] at hstep
  subst hstep
  -- the call block
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel' hwf hM hi
  obtain ⟨hg, hargs, gf, hgf, -, hdst⟩ := hC.wf
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_call, hgf] at hsi
  simp only [Sel.AbiOps.callBlock] at hsi
  split at hsi
  rotate_left
  · cases hsi
  rename_i hlen
  split at hsi
  rotate_left
  · cases hsi
  rename_i al rw hal' hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hok' := hC.sel.ok
  have hnr : ¬ (abiOps k c mb {}).maxRet < gf.ret.length := Nat.not_lt.2 (hL.fnOk_ret gf (by
    obtain ⟨_, _, _, hk', -⟩ := Sel.select_spec hsel'
    obtain ⟨fg, -, hsfg⟩ := hk' g gf hgf
    exact hsfg.ok))
  -- the argument moves
  obtain ⟨t₁, hrun1, hst1, hmem1, hw1, hsp1, hOk1, hother1, hargv1⟩ := hL.run_argLd (oracle := oracle) hO hE hM
    hok' (fun x hx => hargs x (List.mem_of_mem_drop hx))
    (by simp only [List.length_drop, Nat.zero_add]; have := hlen.2; omega) hal'
  have hcode := hC.code
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil, List.append_assoc] at hcode
  obtain ⟨hc₁, hc₂⟩ := Sel.seqAt_append asmLaws hcode
  obtain ⟨hc₂, hc₃⟩ := Sel.seqAt_append asmLaws hc₂
  obtain ⟨hrunA, -, hpcA, hallA⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws t hc₁ hM.rip hM.wx hst1 hrun1
  -- the stack: the import's stack, its return address included, fits below the running frame
  have hdep' : s.depth C.frameModel P + 8 * ((e.sig.stack - 1) / 8 + 1) ≤ (needsOpen C.frameModel I P).getD (C.root P) 0 := by
    have := hdep; simp only [odepth, himp] at this; exact this
  have hdl := hM.depth_le
  have hroom := Sel.matchAt_room hM
  have htop := hM.region.top
  have hj8 : e.sig.stack ≤ 8 * j := by omega
  obtain ⟨ag, hag, hspec⟩ := hok.holds
  have hag' : f.refAddr symTab a (.sym (Sel.fnSym g)) = some ag := hag
  -- the transfer
  obtain ⟨t₂, hst2, hrip2, hsp2, hra2, hw2, hF2, hl2, hR2, hq2, hg2⟩ :=
    step_callSym (oracle := oracle) (cy := t + al.length) (lo := lo) (N := N) (i := j - 1) (hmem1 ▸ hc₂) hag' hpcA
      (by rw [show j - 1 + 1 = j by omega]; exact hsp1.trans hM.sp) (by omega) (hmem1 ▸ hM.region)
      (by rw [hw1]; exact hM.halted)
  -- the callee's entry
  have hcov : Sel.AbiOps.ArgsCover (lf.live P) P := by
    have h := hsel.args ha
    simp only [abiArgs, Bool.and_eq_true] at h
    exact Sel.AbiOps.argsCover_of h.2
  obtain ⟨D', hD', hDlo, hDrel⟩ := hM.data
  have hDD : D = D' := by
    show C.base symTab = D'
    rw [Sel.Conv.base_of hD', conv_absData]; rfl
  subst hDD
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := wa_toNat (by omega)
  have hspm : m.regs.gpr .rsp = Sel.wa lo j := hM.sp
  let vs := argWords k e.sig D (args.map (Flat.Operand.eval s.frame))
  have hfits := hok.fits
  have hargv : ∀ i (h : i < vs.length), e.sig.reads i = true → t₂.regs.gpr (argReg i) = vs[i] := by
    intro i h hrd
    have hi6 : i < 6 := by simp [vs, argWords_length] at h; have := hfits.1; omega
    have hil : i < e.sig.args := by simpa [vs, argWords_length] using h
    rw [argWords_getElem, ite_eq_left hrd, hg2 _ (argReg_ne_rsp i), ← stub_reg hi6]
    have hlive := hok.reads i hil hrd
    have hq := hcov s.fn fn s.pc g args d hM.hfn hi _ hlive
    have := hargv1 (Compile.x64Args.getD i 0) (by simp only [List.length_drop, conv_k]; omega)
      (by simpa using hlive)
    simp only [Nat.zero_add] at this
    refine this.trans ?_
    simp only [conv_k, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  have hbaseOf : e.sig.baseOf t₂.regs vs = B := by
    rw [← hB]
    simp only [Sig.baseOf, Sig.baseOfArgs, hok.base]; rfl
  have hin : ∀ y, e.sig.Owned B vs y → Lin.inDataN D P.mem y 1 = true :=
    fun y hy => hreg.1 vs y hy
  have hown : ∀ y, e.sig.Owned B vs y → y.toNat + 1 ≤ lo := fun y hy => by
    have := hin y hy
    simp [Lin.inDataN] at this; omega
  have hscr : ∀ y, e.sig.Scratch (t₂.regs.gpr .rsp) y →
      y.toNat = lo + (8 * (j - 1) - (e.sig.stack - 8)) +
        (y - (t₂.regs.gpr .rsp - UInt64.ofNat (e.sig.stack - 8))).toNat ∧
      (y - (t₂.regs.gpr .rsp - UInt64.ofNat (e.sig.stack - 8))).toNat < e.sig.stack - 8 := by
    intro y hy
    have hb : (t₂.regs.gpr .rsp - UInt64.ofNat (e.sig.stack - 8)).toNat =
        lo + (8 * (j - 1) - (e.sig.stack - 8)) := by
      rw [hsp2, UInt64.toNat_sub_of_le, hwaj1]
      · simp; omega
      · rw [UInt64.le_iff_toNat_le, hwaj1]; simp; omega
    exact ⟨by rw [toNat_inRange (by omega) hy, hb], hy⟩
  have hpre : Pre e.sig ag vs t₂ :=
    { pc := hrip2
      align := by rw [hsp2, hwaj1]; rw [hspm, hwaj] at hal16; omega
      len := argWords_length _ _ _ _
      argv := hargv
      ret := ⟨_, by rw [hsp2]; exact Sel.readWord_wa hR2 (by omega)⟩
      retW := fun i hi => by
        rw [hsp2, Sel.wa_add, Nat.add_assoc]; exact (hR2.rw _ (by omega)).2
      top := by rw [hsp2, hwaj1]; omega
      low := fun r hr => by
        rw [hbaseOf] at hr
        have := hreg.2 r hr; rw [hsp2, hwaj1]; omega
      rw := fun y hy => by
        rcases hy with hy | hy
        · rw [hbaseOf] at hy
          have := hin y hy
          simp only [Lin.inDataN, decide_eq_true_eq] at this
          obtain ⟨i, hi, rfl⟩ : ∃ i, i < P.mem ∧ y = D + UInt64.ofNat i :=
            ⟨y.toNat - D.toNat, by omega, by
              apply UInt64.toNat_inj.1
              simp [UInt64.toNat_add]; omega⟩
          have h1 := hDrel i hi
          have hF : Memory.Frame m.mem t₂.mem := hmem1 ▸ hF2
          refine ⟨?_, by rw [Sel.writable_frame hF]; exact h1.2.1⟩
          have := h1.1
          simp only [Memory.readable, Memory.permAt, Memory.page] at this ⊢
          rw [hF.1, hF.2.1]; exact this
        · obtain ⟨h1, h2⟩ := hscr y hy
          rw [eq_ofNat (a := y) (x := lo + ((8 * (j - 1) - (e.sig.stack - 8)) + (y - (t₂.regs.gpr .rsp -
            UInt64.ofNat (e.sig.stack - 8))).toNat)) (by omega)]
          exact hR2.rw _ (by omega)
      apart := fun y hy ho => by
        rw [hbaseOf] at ho
        have := hown y ho; have := (hscr y hy).1; omega
      retApart := fun i hi => by
        rw [hbaseOf]
        have hy : (t₂.regs.gpr .rsp + UInt64.ofNat i).toNat = lo + 8 * (j - 1) + i := by
          rw [hsp2, Sel.wa_add]; simp; omega
        refine ⟨fun ho => by have := hown _ ho; omega, fun hs => ?_⟩
        have := hscr _ hs; omega
      running := by rw [hw2, hw1]; exact hM.halted }
  -- the callee's run, from an entry that meets its precondition because the Lin memory and the
  -- machine's agree on the bytes it owns
  have hF02 : Memory.Frame m.mem t₂.mem := hmem1 ▸ hF2
  have hagree : ∀ y, Lin.inDataN D P.mem y 1 = true → t₂.mem.bytes y = s.mem y := by
    intro y hy
    simp only [Lin.inDataN, decide_eq_true_eq] at hy
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < P.mem ∧ y = D + UInt64.ofNat i :=
      ⟨y.toNat - D.toNat, by omega, by
        apply UInt64.toNat_inj.1
        simp [UInt64.toNat_add]; omega⟩
    rw [hl2 _ (by omega), hmem1]
    exact (hDrel i hi).2.2
  have hw2' : t₂.world = s.world := by rw [hw2, hw1, hM.world]
  have hpreM : e.sig.pre oracle (e.sig.baseOf t₂.regs vs) vs t₂.mem.bytes t₂.world := by
    rw [hbaseOf, hw2', hok.preOnOwned oracle B vs t₂.mem.bytes s.mem s.world (argWords_length _ _ _ _)
      fun y hy => hagree y (hin y hy), ← hB]
    exact hpreL
  obtain ⟨n₃, t₃, c₃, hrun3, hcost3, hstk3, hpost3⟩ := hspec oracle vs t₂ (hCtx _ _ hF02 hc) hpre hpreM
  rw [hbaseOf] at hcost3 hpost3
  obtain ⟨-, hc3n, hrun3'⟩ := run_trim (oracle := oracle) n₃ (t₂, 0) (t₃, c₃) hrun3
  simp only [Nat.sub_zero] at hrun3'
  -- the bound on the stack
  let Q : MState Regs → Prop := fun x => (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
    (needsOpen C.frameModel I P).getD (C.root P) 0
  have hwaN : (Sel.wa lo N - Sel.wa lo j).toNat = 8 * (N - j) := by
    rw [UInt64.toNat_sub_of_le, hwaj, wa_toNat (by omega)]
    · omega
    · rw [UInt64.le_iff_toNat_le, hwaj, wa_toNat (by omega)]; omega
  have hQ : ∀ x : MState Regs, (Sel.wa lo j - x.regs.gpr .rsp).toNat ≤ 8 * ((e.sig.stack - 1) / 8 + 1) →
      Q x :=
    fun x hx => by
      have := toNat_sub_le (Sel.wa lo N) (Sel.wa lo j) (x.regs.gpr .rsp)
      show _ ≤ _; omega
  have hsp28 : t₂.regs.gpr .rsp + 8 = Sel.wa lo j := by
    rw [hsp2]; apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, hwaj1, hwaj]; simp; omega
  have h8 : (t₂.regs.gpr .rsp + 8 - t₂.regs.gpr .rsp).toNat = 8 := by
    rw [show t₂.regs.gpr .rsp + 8 - t₂.regs.gpr .rsp = 8 by grind]; rfl
  have hQj : ∀ x : MState Regs, x.regs.gpr .rsp = Sel.wa lo j → Q x := fun x hx =>
    hQ x (by rw [hx]; simp)
  have L1 : Sel.Leg (A := arch) linux oracle Q m t al.length t₁ :=
    ⟨hrunA, hallA.mono fun x hx => hQj x (hx.trans hM.sp)⟩
  have L2 : Sel.Leg (A := arch) linux oracle Q t₁ (t + al.length) 1 t₂ :=
    Sel.Leg.one hst2 (hQj _ (hsp1.trans hM.sp)) (hQ _ (by rw [← hsp28, h8]; omega))
  have L3 : Sel.Leg (A := arch) linux oracle Q t₂ (t + al.length + 1) c₃ t₃ := by
    have h := run_clock (oracle := oracle) (t + al.length + 1) c₃ (t₂, 0) (t₃, c₃) hrun3'
    simp only [Nat.zero_add] at h
    refine ⟨by rw [h, Nat.add_comm c₃], fun i hi x hx => ?_⟩
    obtain ⟨y, hy, hb⟩ := hstk3 i (by omega)
    have h' := run_clock (oracle := oracle) (t + al.length + 1) i (t₂, 0) y hy
    simp only [Nat.zero_add] at h'
    have : x = (y.1, y.2 + (t + al.length + 1)) := by
      have := hx.symm.trans h'; cases this; rfl
    subst this
    exact hQ y.1 (by rw [← hsp28]; omega)
  have L123 := (L1.trans L2).trans L3
  -- the import's outcome in Lin is the machine's
  have hbL : e.sig.baseOfArgs D vs = B := hB
  have hon := hok.onOwned oracle B vs t₂.mem.bytes s.mem s.world (argWords_length _ _ _ _)
    fun y hy => hagree y (hin y hy)
  have hcostEq : e.sig.cost oracle B vs t₂.mem.bytes t₂.world =
      e.sig.cost oracle B vs s.mem s.world := by
    rw [hw2']; exact hon.2.2.2
  have hcnt : (Millipede.X64.counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) =
      ((abiOps k c mb {}).callOps c d gf.ret.length al).length + 1 + (1 + min k gf.frame) := by
    simp only [Millipede.X64.counts, Millipede.X64.instrs, ha, ite_true, hgf]
    rw [show (abiOps k c mb {}).argLd k c 0 (RegAlloc.Live.liveIn (lf.live P) g 0) (args.drop k) =
      some al from hal']
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil] at hcnt
  have hcf : Sel.calleeFrame P g = gf.frame := by simp [Sel.calleeFrame, hgf]
  rw [hcf]
  have hov := hok.overLe oracle B vs s.mem s.world
  simp only [Imp.exec, Export.imp,
    show argWords k e.sig D (args.map (Flat.Operand.eval s.frame)) = vs from rfl, hbL]
  rw [hw2'] at hpost3 hcost3 hcostEq
  split at hpost3
  · -- the callee halted
    rename_i hh
    refine ⟨al.length + 1 + c₃, t₃, L123.run, by omega, by omega, Or.inr ⟨?_, ?_, by omega⟩,
      L123.all⟩
    · rw [← hon.2.1]; exact hh
    · rw [hpost3, hon.2.1]
  · rename_i hh
    have hP := hpost3
    have hrun' : (e.mean oracle B vs s.mem s.world).world.halted = false := by
      rw [← hon.2.1]; simpa using hh
    -- the callee's return
    have hR3 : Sel.Region t₃.mem lo N := Sel.region_frame hR2 hP.frame
    have hF03 : Memory.Frame m.mem t₃.mem := hF02.trans hP.frame
    have hsp3 : t₃.regs.gpr .rsp = Sel.wa lo j := by rw [hP.sp, hsp28]
    have hrip3 : t₃.regs.rip = a + UInt64.ofNat (f.labelOff s.pc) +
        UInt64.ofNat (Asm.seqSize arch (al.map (selOps k c mb {}).op)) +
        UInt64.ofNat (Asm.seqSize arch [(abiOps k c mb {}).xfer g]) := by
      have h1 := hP.pc
      rw [hsp2, Sel.readWord_wa hR2 (by omega), hra2] at h1
      exact (Option.some.inj h1).symm
    have hw3 : t₃.world = (e.mean oracle B vs s.mem s.world).world := hP.world.trans hon.2.1
    -- the words from the running frame up are those before the call
    have hwords : ∀ q, j ≤ q → q < N → Sel.word t₃.mem lo q = Sel.word m.mem lo q := by
      intro q h1 h2
      refine (word_congr fun i hi => ?_).trans (by rw [hq2 q h2 (by omega), hmem1])
      have hy : (Sel.wa lo q + UInt64.ofNat i).toNat = lo + 8 * q + i := by
        rw [Sel.wa_add]; simp; omega
      have hno : ¬ e.sig.Owned B vs (Sel.wa lo q + UInt64.ofNat i) := fun ho => by
        have := hown _ ho; omega
      have hns : ¬ e.sig.Scratch (t₂.regs.gpr .rsp) (Sel.wa lo q + UInt64.ofNat i) := fun hs => by
        have := hscr _ hs; omega
      exact hP.other _ (by rw [hbaseOf]; exact hno) hns
    -- the preserved registers
    have hk6 : k ≤ 6 := hk.1
    have hpregs : ∀ y, y < 6 → t₃.regs.gpr (preg y) = m.regs.gpr (preg y) := fun y hy => by
      rw [hP.saved _ (preg_mem_saved hy), hg2 _ (preg_ne_rsp y)]
      exact hother1 _ (fun q _ he => preg_ne_creg y _ he) (preg_ne_rax y)
    have hB3 : (conv k c mb {} bt lf).regOk symTab t₃.regs :=
      KeepsCaller.of_eq (fun y _ hy => hpregs y hy) hM.regOk
    -- the result moves
    have hOk3 : (selOps k c mb {}).Ok t₃ :=
      hL.ok_pc (addr := a) (fc := f) (l := s.pc) (b := al.map (selOps k c mb {}).op ++ [(abiOps k c mb {}).xfer g])
        trivial (by
          show t₃.regs.rip = _
          rw [hrip3, Asm.seqSize_append]; simp only [UInt64.ofNat_add, UInt64.add_assoc])
    have hlenG : gf.ret.length = e.sig.rets := by
      obtain ⟨gf', h1, h2⟩ := hok.rets; rw [hgf] at h1; cases h1; exact h2
    have hlenR : (e.mean oracle B vs s.mem s.world).rets.length = gf.ret.length := by
      rw [← hon.1, hP.len, hlenG]
    have hfw := (conv k c mb {} bt lf).fw_call fn _ _ _ (List.mem_of_getElem? hi)
    have hroomF : j + (conv k c mb {} bt lf).fw fn ≤ N := hM.room
    obtain ⟨m₄, hr₄, hs₄, hlen₄, hS₄, hsp₄, hslot₄, hq₄, hp₄⟩ := hL.res.run_retW (oracle := oracle) hO hE
      (List.mem_of_getElem? hM.hfn) hok' (by omega) hdst (Nat.le_of_not_lt hnr) hrw hR3 hsp3 hM.ok
      (by rw [hw3]; exact hrun') hOk3
    have hc₃' : Sel.SeqAt t₃.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc) +
        UInt64.ofNat (Asm.seqSize arch (al.map (selOps k c mb {}).op)) +
        UInt64.ofNat (Asm.seqSize arch [(abiOps k c mb {}).xfer g])) (rw.map (selOps k c mb {}).op) := by
      obtain ⟨ins, code, hr, hen, hcd⟩ := hc₃
      exact ⟨ins, code, hr, hen, Sel.codeAt_frame hM.wx hF03 _ _ hcd⟩
    obtain ⟨hrunS, -, hpcS, hallS⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws
      (t + (al.length + 1 + c₃)) hc₃' hrip3 (hF03.wxorx hM.wx) hs₄ hr₄
    have L4 : Sel.Leg (A := arch) linux oracle Q t₃ (t + (al.length + 1 + c₃)) rw.length m₄ :=
      ⟨hrunS, hallS.mono fun x hx => hQj x (hx.trans hsp3)⟩
    have L := L123.trans L4
    simp only [Sel.AbiOps.res, abiOps, List.length_nil, Nat.zero_add] at hlen₄
    refine ⟨al.length + 1 + c₃ + rw.length, m₄, L.run, by omega, by rw [hlenG] at hlen₄; omega, Or.inl ?_, L.all⟩
    -- the relation after the call
    have hkill : ∀ y, y < k + c → ((conv k c mb {} bt lf).kill (.call g args d) y = false ∨
        RegAlloc.Live.defs P (.call g args d) y = true) → ¬ (d ≤ y ∧ y < d + gf.ret.length) → y < k := by
      intro y hyc hky hd
      refine Nat.lt_of_not_le fun hyk => ?_
      rcases hky with h | h
      · rw [hL.kill_call _ _ _ y hyk hyc] at h; cases h
      · simp [RegAlloc.Live.defs, RegAlloc.retLen, hgf] at h; omega
    have hres3 : ∀ i, i < gf.ret.length →
        t₃.regs.gpr (abiRes i) = (e.mean oracle B vs s.mem s.world).rets.getD i 0 := by
      intro i hi
      have hi2 : i < 2 := by have := hfits.2; omega
      have hio : i < (e.mean oracle B vs t₂.mem.bytes s.world).rets.length := by rw [hon.1]; omega
      rw [← resReg_eq hi2, hP.rets i hio, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [hon.1]
    have hS : ∀ y, y < fn.frame → ((conv k c mb {} bt lf).kill (.call g args d) y = false ∨
        RegAlloc.Live.defs P (.call g args d) y = true) →
        Sel.locVal (conv k c mb {} bt lf) lo m₄ j y =
          Flat.Frame.writes s.frame d (e.mean oracle B vs s.mem s.world).rets y := by
      intro y hy hky
      have hl : (if y < k + c then m.regs.gpr (loc k y) else Sel.word m.mem lo (j + y - c)) =
        s.frame y := hM.locs y hy
      show (if y < k + c then m₄.regs.gpr (loc k y) else Sel.word m₄.mem lo (j + y - c)) = _
      rw [Sel.writes_apply, hlenR]
      by_cases hyc : y < k + c
      · rw [ite_eq_left hyc] at hl ⊢
        have h4 : m₄.regs.gpr (loc k y) = if d ≤ y ∧ y < d + gf.ret.length then
            t₃.regs.gpr (abiRes (y - d)) else t₃.regs.gpr (loc k y) := hp₄ y hyc
        rw [h4]
        by_cases hd : d ≤ y ∧ y < d + gf.ret.length
        · rw [ite_eq_left hd, ite_eq_left hd]; exact hres3 _ (by omega)
        · rw [ite_eq_right hd, ite_eq_right hd]
          have hyk := hkill y hyc hky hd
          rw [loc_of_lt hyk, hpregs y (by omega), ← loc_of_lt hyk]; exact hl
      · rw [ite_eq_right hyc] at hl ⊢
        have hfs : y - c < (conv k c mb {} bt lf).fw fn :=
          (conv k c mb {} bt lf).fw_slot fn y hy (by show k + c ≤ y; omega)
        have hyN : j + y - c < N := by omega
        by_cases hd : d ≤ y ∧ y < d + gf.ret.length
        · rw [ite_eq_left hd]
          exact (hslot₄ y (by show k + c ≤ y; omega) hd.1 hd.2).trans (hres3 _ (by omega))
        · rw [ite_eq_right hd, hq₄ _ hyN (fun x h1 h2 h3 he => by
            change k + c ≤ x at h1; change j + y - c = j + x - c at he
            exact hd ⟨by omega, by omega⟩), hwords _ (by omega) hyN]
          exact hl
    have hsave : ∀ x, x < min (conv k c mb {} bt lf).k fn.frame → x < (conv k c mb {} bt lf).fw fn →
        Sel.word m₄.mem lo (j + x) = Sel.word m.mem lo (j + x) := fun x hx hxw => by
      change x < min k fn.frame at hx
      change x < (conv k c mb {} bt lf).fw fn at hxw
      have := Nat.min_le_left k fn.frame
      rw [hq₄ _ (by omega) (fun y h1 _ _ he => by
        change k + c ≤ y at h1; change j + x = j + y - c at he; omega),
        hwords _ (by omega) (by omega)]
    have hcw : ∀ q, j + (conv k c mb {} bt lf).fw fn ≤ q → q < N →
        Sel.word m₄.mem lo q = Sel.word m.mem lo q := fun q h1 h2 => by
      rw [hq₄ q h2 (fun y hy1 hy2 hy3 he => by
        change k + c ≤ y at hy1; change q = j + y - c at he
        have : y - c < (conv k c mb {} bt lf).fw fn :=
          (conv k c mb {} bt lf).fw_slot fn y (by omega) (by show k + c ≤ y; omega)
        omega), hwords q (by omega) h2]
    have hreg : ∀ x, x < (conv k c mb {} bt lf).k → (conv k c mb {} bt lf).saves P s.fn x = false →
        (conv k c mb {} bt lf).reg m₄.regs x = (conv k c mb {} bt lf).reg m.regs x := fun x hxk hs => by
      change x < k at hxk
      change m₄.regs.gpr (loc k x) = m.regs.gpr (loc k x)
      have h4 : m₄.regs.gpr (loc k x) = if d ≤ x ∧ x < d + gf.ret.length then
          t₃.regs.gpr (abiRes (x - d)) else t₃.regs.gpr (loc k x) := hp₄ x (by show x < k + c; omega)
      have hd : ¬ (d ≤ x ∧ x < d + gf.ret.length) := fun hd => by
        have hs' : Sel.abiSaves k P s.fn x = false :=
          (congrFun (congrFun (congrFun hL.saves P) s.fn) x).symm.trans hs
        have := Sel.abiSaves_spec hM.hfn hxk (by omega) hs' (List.mem_of_getElem? hi)
          (by simp [RegAlloc.Live.defs, RegAlloc.retLen, hgf]; omega)
        cases this
      rw [h4, ite_eq_right hd, loc_of_lt hxk, hpregs x (by omega)]
    have hFm4 : Memory.Frame m.mem m₄.mem := hF03.trans hS₄.frame
    have hD : Sel.DataOk (conv k c mb {} bt lf) P symTab lo m₄.mem (e.mean oracle B vs s.mem s.world).bytes := by
      refine ⟨D, hD', hDlo, fun i hi => ?_⟩
      have h1 := hDrel i hi
      have hy : (D + UInt64.ofNat i).toNat = D.toNat + i := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp; omega
      have hin : Lin.inDataN D P.mem (D + UInt64.ofNat i) 1 = true := by
        simp only [Lin.inDataN, decide_eq_true_eq]; omega
      refine ⟨?_, by rw [Sel.writable_frame hFm4]; exact h1.2.1, ?_⟩
      · have := h1.1
        simp only [Memory.readable, Memory.permAt, Memory.page] at this ⊢
        rw [hFm4.1, hFm4.2.1]; exact this
      · rw [hS₄.low _ (by omega)]
        show _ = (e.mean oracle B vs s.mem s.world).bytes (D + UInt64.ofNat i)
        by_cases ho : e.sig.Owned B vs (D + UInt64.ofNat i)
        · rw [hP.owned _ (by rw [hbaseOf]; exact ho), hon.2.2.1 _ ho]
        · rw [hP.other _ (by rw [hbaseOf]; exact ho) (fun hs => by have := (hscr _ hs).1; omega),
            hok.keeps oracle B vs s.mem s.world _ ho, hagree _ hin]
    have hpc' : m₄.regs.rip = a + UInt64.ofNat (f.labelOff s.pc) +
        UInt64.ofNat (Asm.seqSize arch ((Sel.AbiOps.callOps (abiOps k c mb {}) (conv k c mb {} bt lf).c d
          gf.ret.length al).map (selOps k c mb {}).op ++ [(abiOps k c mb {}).xfer g] ++
          rw.map (selOps k c mb {}).op)) := by
      refine hpcS.trans ?_
      simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
      rw [Asm.seqSize_append, Asm.seqSize_append]
      simp only [UInt64.ofNat_add, UInt64.add_assoc]
    obtain ⟨s'', h1, h2⟩ := Sel.sim_leg_kill
      (s' := ⟨s.fn, s.pc + 1, s.frame.writes d (e.mean oracle B vs s.mem s.world).rets, s.stack,
        (e.mean oracle B vs s.mem s.world).bytes, (e.mean oracle B vs s.mem s.world).world,
        s.clock + (e.sig.cost oracle B vs s.mem s.world - e.over)⟩)
      hM hi hsel.clobOk hC.blk (hsp₄.trans (hsp3.trans hspm.symm)) hFm4 hpc'
      (Sel.runIs_regOk hs₄ hr₄ hB3) (hS₄.world.trans hw3) hrun' rfl rfl rfl hS hsave hcw hreg hD
      (fun h => by rw [Sel.Conv.lra_call _ fn _ _ _ (List.mem_of_getElem? hi)] at h; cases h)
    exact ⟨⟨s'', h1, fn, f, a, j, h2⟩, hlenR.trans hlenG⟩

end Millipede.Comp.X64
