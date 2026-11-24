module

public import Millipede.Target.A64.MacOS
public import Millipede.Target.SelRun

@[expose] public section

/-!
# The macOS system-call routine does what `svc #0` does

A selected block for arm64 Linux makes a system call with `svc #0`, and the macOS backend
replaces that instruction by `bl mp_mac_sys`. This module runs the macOS machine through the
`bl` and the routine and compares the result with one step of the Linux machine through
`svc #0` from the same state. For `read` and `write` the two end with the same memory, the same
world, the same `pc` and the same registers except `x16`, `x17` and `x30`, after at most 10
machine steps. For `exit` both worlds halt with the same trace after 5 steps.

The routine is given as `sysIs`, its instructions with the branches resolved, which do not depend
on where it is placed. The proof needs W^X memory, so that the bytes a `read` writes leave the
routine's code in place.
-/

namespace Millipede.A64.Mac

open Sel

/-- The instructions of `mp_mac_sys` at any address, with its branches resolved. -/
def sysIs : List Instr :=
  [.addImm true true true 31 8 93 false, .bcond .eq 8, .addImm true true false 16 8 60 false,
   .logReg .orr true 17 31 1, .svc 0x80, .bcond .cc 2, .addReg true true false 0 31 0,
   .logReg .orr true 1 31 17, .ret 30, .mov .z true 16 1 0, .svc 0x80, .b false 0]

/-- The bytes of `mp_mac_sys`. -/
def sysBytes : List UInt8 := sysIs.flatMap bytes

/-- The routine's instructions encode to `sysBytes`. -/
theorem sysIs_encode : Asm.encodeAll isa sysIs = some sysBytes := by rfl

/-- The machine of macOS. -/
abbrev Mm : Sem := Sel.M (A := arch) macos

/-- One machine step executes the instruction at `pc`. -/
theorem stepI {ω : Oracle} {s s' : State} {i : Instr} {c : Nat} (hh : s.world.halted = false)
    (hv : i.valid = true) (hc : s.mem.CodeAt s.regs.pc (bytes i))
    (hx : exec (macos.trap ω) i 4 s = some s') : Mm.step ω (s, c) = some (s', c + 1) :=
  Sel.step_exec (A := arch) macos laws hh (show isa.encode i = some (bytes i) by simp [isa, hv])
    hc (by rw [bytes_length]; exact hx)

/-- An address `4 k` past an aligned one is aligned. -/
theorem pc_mod {a : UInt64} (ha : a % 4 = 0) (k : Nat) :
    (a + UInt64.ofNat (4 * k)) % 4 = 0 := by
  have h := congrArg UInt64.toNat ha
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add] at h ⊢; omega

/-- Instruction `k` of a list sits `4 k` bytes past the start of its code. -/
theorem codeAt_get {m : Memory} : ∀ {is : List Instr} {a : UInt64} {k : Nat} {i : Instr},
    m.CodeAt a (is.flatMap bytes) → is[k]? = some i → m.CodeAt (a + UInt64.ofNat (4 * k)) (bytes i)
  | [], _, _, _, _, h => by simp at h
  | j :: is, a, 0, i, hc, h => by
    cases h; simpa using (codeAt_append m a _ _ (by simpa using hc)).1
  | j :: is, a, k + 1, i, hc, h => by
    have h2 := (codeAt_append m a _ _ (by simpa using hc)).2
    rw [bytes_length] at h2
    have := codeAt_get h2 (by simpa using h)
    rwa [UInt64.add_assoc, ← UInt64.ofNat_add, show 4 + 4 * k = 4 * (k + 1) by omega] at this

/-- A run of `n + 1` steps starts with the instruction at `pc`. -/
theorem run_exec {ω : Oracle} {s s' : State} {i : Instr} {c n : Nat} (hh : s.world.halted = false)
    (hv : i.valid = true) (hc : s.mem.CodeAt s.regs.pc (bytes i))
    (hx : exec (macos.trap ω) i 4 s = some s') : Mm.run ω (s, c) (n + 1) = Mm.run ω (s', c + 1) n := by
  show (Mm.step ω (s, c)).bind _ = _
  rw [stepI hh hv hc hx]; rfl

/-- A system call of the Linux model answered by `macos` from a state with the same memory, world
and call: the same memory and world, with the result written as `setRet` writes it. -/
theorem trap_link {ω : Oracle} {u v t : State} (hs : macos.sysCall v = linux.sysCall u)
    (ho : macos.sysOut v = linux.sysOut u) (hm : v.mem = u.mem) (hw : v.world = u.world)
    (hl : linux.trap ω u = some t) :
    ∃ res, macos.trap ω v = some { v with mem := t.mem, world := t.world, regs := setRet res v.regs } ∧
      t.regs = u.regs.set 0 res := by
  unfold Abi.trap at hl ⊢
  rw [hs, ho, hm, hw]
  split at hl
  · obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨_, by show Option.map _ (u.mem.writeAll _ _) = _; rw [hm']; rfl, rfl⟩
  · cases hl

/-- `subs` computes the difference. -/
theorem addSub_sub (x y : UInt64) : (addSub true true x y).1 = x - y := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  have hx := x.toBitVec.isLt
  have hy := y.toBitVec.isLt
  simp [addSub, addWithCarry, BitVec.toNat_not, BitVec.toNat_sub] at hx hy ⊢; omega

/-- `svc` hands the state to the system-call handler and continues after it. -/
theorem exec_svc {ω : Oracle} {s : State} (i : BitVec 16) (h : s.regs.pc % 4 = 0) :
    exec (macos.trap ω) (.svc i) 4 s =
      (macos.trap ω s).map (fun s' => State.goto s' s'.regs (s.regs.pc + 4)) := by
  simp [exec, h]

/-- `bl mp_mac_sys` for `read` or `write` does what `svc #0` does on Linux. Take a state at a
`bl` to the routine's code at `a`, with the Linux call number 63 or 64 in `x8`, in which the Linux
machine's `svc #0` gives `t`. Within 10 steps the macOS machine reaches a state with the memory,
world and `pc` of `t` and the registers of `t` except `x16`, `x17` and `x30`. -/
theorem sys_ok {ω : Oracle} {s t : State} {c : Nat} {imm : BitVec 26} {a : UInt64}
    (hh : s.world.halted = false) (hwx : s.mem.WxorX)
    (hbl : s.mem.CodeAt s.regs.pc (bytes (.b true imm)))
    (htgt : s.regs.pc + (sext imm <<< 2) = a) (hp : s.regs.pc % 4 = 0) (ha : a % 4 = 0)
    (hc : s.mem.CodeAt a sysBytes) (hx8 : s.regs.x 8 = 63 ∨ s.regs.x 8 = 64)
    (hlin : exec (linux.trap ω) (.svc 0) 4 s = some t) :
    ∃ n s', n ≤ 10 ∧ Mm.run ω (s, c) n = some (s', c + n) ∧ s'.mem = t.mem ∧ s'.world = t.world ∧
      s'.regs.pc = t.regs.pc ∧ ∀ k, k ≠ 16 → k ≠ 17 → k ≠ 30 → s'.regs.x k = t.regs.x k := by
  -- the Linux call
  obtain ⟨t0, hl0, rfl⟩ : ∃ t0 : State, linux.trap ω s = some t0 ∧ t = t0.goto t0.regs (s.regs.pc + 4) := by
    simp only [exec, hp] at hlin
    obtain ⟨t0, h1, h2⟩ := Option.map_eq_some_iff.mp hlin
    exact ⟨t0, h1, h2.symm⟩
  have hF := (linux.trap_respects ω s t0 hl0).1
  -- the code
  have c1 : s.mem.CodeAt a (bytes (.addImm true true true 31 8 93 false)) := by
    simpa using codeAt_get (k := 0) hc rfl
  have c2 : s.mem.CodeAt (a + 4) (bytes (.bcond .eq 8)) := codeAt_get (k := 1) hc rfl
  have c3 : s.mem.CodeAt (a + 8) (bytes (.addImm true true false 16 8 60 false)) := codeAt_get (k := 2) hc rfl
  have c4 : s.mem.CodeAt (a + 12) (bytes (.logReg .orr true 17 31 1)) := codeAt_get (k := 3) hc rfl
  have c5 : s.mem.CodeAt (a + 16) (bytes (.svc 0x80)) := codeAt_get (k := 4) hc rfl
  have c6 : t0.mem.CodeAt (a + 20) (bytes (.bcond .cc 2)) :=
    codeAt_frame hwx hF _ _ (codeAt_get (k := 5) hc rfl)
  have c7 : t0.mem.CodeAt (a + 24) (bytes (.addReg true true false 0 31 0)) :=
    codeAt_frame hwx hF _ _ (codeAt_get (k := 6) hc rfl)
  have c8 : t0.mem.CodeAt (a + 28) (bytes (.logReg .orr true 1 31 17)) :=
    codeAt_frame hwx hF _ _ (codeAt_get (k := 7) hc rfl)
  have c9 : t0.mem.CodeAt (a + 32) (bytes (.ret 30)) :=
    codeAt_frame hwx hF _ _ (codeAt_get (k := 8) hc rfl)
  have m1 : (a + 4) % 4 = 0 := pc_mod ha 1
  have m2 : (a + 8) % 4 = 0 := pc_mod ha 2
  have m3 : (a + 12) % 4 = 0 := pc_mod ha 3
  have m4 : (a + 16) % 4 = 0 := pc_mod ha 4
  have m5 : (a + 20) % 4 = 0 := pc_mod ha 5
  have m6 : (a + 24) % 4 = 0 := pc_mod ha 6
  have m7 : (a + 28) % 4 = 0 := pc_mod ha 7
  have m8 : (a + 32) % 4 = 0 := pc_mod ha 8
  have hx8' : s.regs.x (BitVec.ofNat 5 8) = 63 ∨ s.regs.x (BitVec.ofNat 5 8) = 64 := hx8
  have hor : ∀ v : UInt64, bin true (LogOp.eval .orr) 0 v = v := by
    intro v; simp [bin, LogOp.eval]
  -- the run up to the call
  let p := s.regs.pc
  let f1 := (addSub true true (s.regs.x 8) 93).2
  have hz : f1.z = false := by rcases hx8 with h8 | h8 <;> simp only [f1, h8] <;> decide
  let r3 : Regs := { (s.regs.set 30 (p + 4)).set 16 (s.regs.x 8 - 60) with flags := f1, pc := a + 12 }
  let r4 : Regs := { r3.set 17 (s.regs.x 1) with pc := a + 16 }
  let s1 : State := s.goto (s.regs.set 30 (p + 4)) a
  let s2 : State := s.goto { s.regs.set 30 (p + 4) with flags := f1 } (a + 4)
  let s3 : State := s.goto { s.regs.set 30 (p + 4) with flags := f1 } (a + 8)
  let s3' : State := { s with regs := r3 }
  let s4 : State := { s with regs := r4 }
  have h4 : ∀ n, Mm.run ω (s, c) (n + 5) = Mm.run ω (s4, c + 5) n := by
    intro n
    rw [run_exec (s' := s1) hh rfl hbl (by simp [exec, hp, s1, htgt, p]),
      run_exec (s := s1) (s' := s2) hh rfl c1 (by simp [exec, ha, s1, s2, State.goto, Regs.setZ, f1]),
      run_exec (s := s2) (s' := s3) hh rfl c2 (by simp [exec, m1, s2, s3, State.goto, hz, Cond.holds, UInt64.add_assoc]),
      run_exec (s := s3) (s' := s3') hh rfl c3 (by simp [exec, m2, s3, s3', r3, State.goto, addSub_sub, UInt64.add_assoc, Regs.set]),
      run_exec (s := s3') (s' := s4) hh rfl c4 (by simp [exec, m3, s3', s4, r3, r4, State.goto, Regs.getZ, Regs.setZ, hor, UInt64.add_assoc, Regs.set])]
  -- the call
  have hs : macos.sysCall s4 = linux.sysCall s := by
    rcases hx8' with h8 | h8 <;> simp [macos, linux, Abi.linux, s4, r4, r3, h8, LinuxNums.a64, Regs.set]
  have ho : macos.sysOut s4 = linux.sysOut s := by
    rcases hx8' with h8 | h8 <;> simp [macos, linux, Abi.linux, s4, r4, r3, h8, LinuxNums.a64, Regs.set]
  obtain ⟨res, hm4, hres⟩ := trap_link hs ho rfl rfl hl0
  have hhalt : t0.world.halted = false := by
    unfold Abi.trap at hl0
    split at hl0
    · rename_i cl nr hsc
      obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp hl0
      have : nr = false := by
        rcases hx8' with h8 | h8 <;> simp [linux, Abi.linux, h8, LinuxNums.a64] at hsc
        · exact hsc.2
        · obtain ⟨_, _, _, rfl⟩ := hsc; rfl
      simp [World.ask, hh, this]
    · cases hl0
  let r5 : Regs := { setRet res r4 with pc := a + 20 }
  let s5 : State := { s with mem := t0.mem, world := t0.world, regs := r5 }
  have h5 : ∀ n, Mm.run ω (s, c) (n + 6) = Mm.run ω (s5, c + 6) n := by
    intro n
    rw [show n + 6 = n + 1 + 5 by omega, h4,
      run_exec (s := s4) (s' := s5) hh rfl c5 (by rw [exec_svc _ m4, hm4]; show some _ = some s5; simp [State.goto, s4, r4, s5, r5, UInt64.add_assoc])]
  have hb2 : (20 : UInt64) + sext (BitVec.ofNat 19 2) <<< 2 = 28 := by decide
  have hp5 : r5.x (BitVec.ofNat 5 30) = p + 4 := rfl
  have h17 : r5.x (BitVec.ofNat 5 17) = s.regs.x 1 := rfl
  -- the final registers: `x1` restored, `x0` the result
  have hfin : ∀ (r : Regs), r.x 0 = res → (∀ k : Reg, k ≠ 0 → k ≠ 1 → r.x k = r5.x k) →
      ∀ k : Reg, k ≠ 16 → k ≠ 17 → k ≠ 30 → (r.set 1 (s.regs.x 1)).x k = t0.regs.x k := by
    intro r h0 hr k h16 h17' h30
    rw [hres]
    by_cases e0 : k = 0
    · subst e0; simpa [Regs.set] using h0
    by_cases e1 : k = 1
    · subst e1; simp [Regs.set]
    · simp only [Regs.set, e1, ite_false, e0]
      rw [hr k e0 e1]
      simp_all [r5, r4, r3, setRet, Regs.set]
  cases he : isErr res
  · -- a successful call returns at once
    let s6 : State := { s5 with regs := { r5 with pc := a + 28 } }
    let s7 : State := { s5 with regs := { r5.set 1 (s.regs.x 1) with pc := a + 32 } }
    let s8 : State := { s5 with regs := { r5.set 1 (s.regs.x 1) with pc := p + 4 } }
    refine ⟨9, s8, by omega, ?_, rfl, rfl, by simp [s8, State.goto, p], fun k h16 h17' h30 => ?_⟩
    · rw [show 9 = 0 + 1 + 1 + 1 + 6 by rfl, h5,
        run_exec (s := s5) (s' := s6) hhalt rfl c6 (by simp [exec, m5, State.goto, s5, s6, r5, setRet, he, Cond.holds, UInt64.add_assoc, hb2]),
        run_exec (s := s6) (s' := s7) hhalt rfl c8 (by simp [exec, m7, State.goto, s6, s7, Regs.getZ, Regs.setZ, hor, h17, UInt64.add_assoc, Regs.set]),
        run_exec (s := s7) (s' := s8) hhalt rfl c9 (by simp [exec, m8, State.goto, s7, s8, Regs.getZ, Regs.set, hp5])]
      rfl
    · exact hfin r5 (by simp [r5, setRet, he, Regs.set]) (fun _ _ _ => rfl) k h16 h17' h30
  · -- a failed call negates the result first
    let s6 : State := { s5 with regs := { r5 with pc := a + 24 } }
    let s7 : State := { s5 with regs := { r5.set 0 res with pc := a + 28 } }
    let s8 : State := { s5 with regs := { (r5.set 0 res).set 1 (s.regs.x 1) with pc := a + 32 } }
    let s9 : State := { s5 with regs := { (r5.set 0 res).set 1 (s.regs.x 1) with pc := p + 4 } }
    refine ⟨10, s9, by omega, ?_, rfl, rfl, by simp [s9, State.goto, p], fun k h16 h17' h30 => ?_⟩
    · rw [show 10 = 0 + 1 + 1 + 1 + 1 + 6 by rfl, h5,
        run_exec (s := s5) (s' := s6) hhalt rfl c6 (by simp [exec, m5, State.goto, s5, s6, r5, setRet, he, Cond.holds, UInt64.add_assoc]),
        run_exec (s := s6) (s' := s7) hhalt rfl c7 (by simp [exec, m6, State.goto, s6, s7, r5, setRet, he, Regs.getZ, Regs.setZ, addSub_sub, UInt64.add_assoc, Regs.set]),
        run_exec (s := s7) (s' := s8) hhalt rfl c8 (by simp [exec, m7, State.goto, s7, s8, Regs.getZ, Regs.setZ, hor, Regs.set, h17, UInt64.add_assoc]),
        run_exec (s := s8) (s' := s9) hhalt rfl c9 (by simp [exec, m8, State.goto, s8, s9, Regs.getZ, Regs.set, hp5])]
      rfl
    · exact hfin (r5.set 0 res) (by simp [Regs.set]) (fun k h0 _ => by simp only [Regs.set]; exact ite_eq_right h0) k h16 h17' h30

/-- `bl mp_mac_sys` for `exit` does what `svc #0` does on Linux: after 5 steps the macOS machine
has halted with the world of the Linux machine's `svc #0`. -/
theorem sys_exit {ω : Oracle} {s t : State} {c : Nat} {imm : BitVec 26} {a : UInt64}
    (hh : s.world.halted = false) (hbl : s.mem.CodeAt s.regs.pc (bytes (.b true imm)))
    (htgt : s.regs.pc + (sext imm <<< 2) = a) (hp : s.regs.pc % 4 = 0) (ha : a % 4 = 0)
    (hc : s.mem.CodeAt a sysBytes) (hx8 : s.regs.x 8 = 93)
    (hlin : exec (linux.trap ω) (.svc 0) 4 s = some t) :
    ∃ s', Mm.run ω (s, c) 5 = some (s', c + 5) ∧ s'.world = t.world ∧ s'.world.halted = true := by
  obtain ⟨t0, hl0, rfl⟩ : ∃ t0 : State, linux.trap ω s = some t0 ∧ t = t0.goto t0.regs (s.regs.pc + 4) := by
    simp only [exec, hp] at hlin
    obtain ⟨t0, h1, h2⟩ := Option.map_eq_some_iff.mp hlin
    exact ⟨t0, h1, h2.symm⟩
  have hx8' : s.regs.x (BitVec.ofNat 5 8) = 93 := hx8
  have c1 : s.mem.CodeAt a (bytes (.addImm true true true 31 8 93 false)) := by
    simpa using codeAt_get (k := 0) hc rfl
  have c2 : s.mem.CodeAt (a + 4) (bytes (.bcond .eq 8)) := codeAt_get (k := 1) hc rfl
  have c8 : s.mem.CodeAt (a + 36) (bytes (.mov .z true 16 1 0)) := codeAt_get (k := 9) hc rfl
  have c9 : s.mem.CodeAt (a + 40) (bytes (.svc 0x80)) := codeAt_get (k := 10) hc rfl
  have m1 : (a + 4) % 4 = 0 := pc_mod ha 1
  have m7 : (a + 36) % 4 = 0 := pc_mod ha 9
  have m8 : (a + 40) % 4 = 0 := pc_mod ha 10
  have hb6 : (4 : UInt64) + sext (BitVec.ofNat 19 8) <<< 2 = 36 := by decide
  let p := s.regs.pc
  let f1 := (addSub true true (s.regs.x 8) 93).2
  have hz : f1.z = true := by simp only [f1, hx8]; decide
  let s1 : State := s.goto (s.regs.set 30 (p + 4)) a
  let s2 : State := s.goto { s.regs.set 30 (p + 4) with flags := f1 } (a + 4)
  let s3 : State := s.goto { s.regs.set 30 (p + 4) with flags := f1 } (a + 36)
  let s4 : State := s.goto { (s.regs.set 30 (p + 4)).set 16 1 with flags := f1 } (a + 40)
  have hs : macos.sysCall s4 = linux.sysCall s := by
    simp [macos, linux, Abi.linux, s4, State.goto, hx8', LinuxNums.a64]
  have ho : macos.sysOut s4 = linux.sysOut s := by
    simp [macos, linux, Abi.linux, s4, State.goto, hx8', LinuxNums.a64]
  obtain ⟨res, hm4, -⟩ := trap_link hs ho rfl rfl hl0
  let s5 : State := { s with mem := t0.mem, world := t0.world, regs := { setRet res s4.regs with pc := a + 44 } }
  refine ⟨s5, ?_, rfl, ?_⟩
  · rw [show 5 = 0 + 1 + 1 + 1 + 1 + 1 by rfl,
      run_exec (s' := s1) hh rfl hbl (by simp [exec, hp, s1, htgt, p]),
      run_exec (s := s1) (s' := s2) hh rfl c1 (by simp [exec, ha, s1, s2, State.goto, Regs.setZ, f1]),
      run_exec (s := s2) (s' := s3) hh rfl c2 (by simp [exec, m1, s2, s3, State.goto, hz, Cond.holds, UInt64.add_assoc, hb6]),
      run_exec (s := s3) (s' := s4) hh rfl c8 (by simp [exec, m7, s3, s4, State.goto, Regs.setZ, movVal, wid, UInt64.add_assoc, Regs.set]),
      run_exec (s := s4) (s' := s5) hh rfl c9 (by rw [exec_svc _ m8, hm4]; show some _ = some s5; simp [State.goto, s4, s5, UInt64.add_assoc])]
    rfl
  · show t0.world.halted = true
    unfold Abi.trap at hl0
    split at hl0
    · rename_i cl nr hsc
      obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp hl0
      simp [linux, Abi.linux, hx8', LinuxNums.a64] at hsc
      obtain ⟨rfl, rfl⟩ := hsc
      simp [World.ask, hh]
    · cases hl0

end Millipede.A64.Mac
