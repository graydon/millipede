module

public import Millipede.Object.ModuleC

@[expose] public section

/-!
# The object that `Mod.objectC` writes

`Mod.objectC` writes the object of `Mod.objectCObj` as one relocatable ELF file, with the entry
function's symbol as its entry and the entry function's recorded stack as its stack. This file reads
those facts off a successful write.

Theorem map. `objectC_inv` gives the object, its bytes, its entry symbol and its stack, and
`objectCObj_inv` says that the object is `Obj.concat` of the kept objects and buffers of the
modules in link order, after the checks of `linkChecks`.
-/

namespace Millipede.Mod

/-- A successful `objectC` wrote the object `o` of `objectCObj` as its bytes, with the entry
function's symbol as its entry and `objectCObj`'s stack as its stack. -/
theorem objectC_inv {T : Tgt} {ms : List Out} {obj : Compile.SysObject} (h : objectC T ms = .ok obj) :
    ∃ (o : Obj) (stack : Nat), objectCObj T ms = .ok (o, stack) ∧
      ElfRel.writeByteArray ElfRel.x64 o = .ok obj.bytes ∧ obj.entry = entrySym ∧ obj.stack = stack := by
  unfold objectC at h
  cases hc : objectCObj T ms with
  | error e => simp [hc, bind, Except.bind] at h
  | ok r =>
    obtain ⟨o, stack⟩ := r
    cases hw : ElfRel.writeByteArray ElfRel.x64 o with
    | error e => simp [hc, hw, bind, Except.bind] at h
    | ok bytes =>
      simp only [hc, hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨o, stack, rfl, hw, rfl, rfl⟩

/-- A successful `objectCObj` passed `linkChecks` and concatenated, for the modules `ms'` in link
order, which are `ms` or their order by `orderOuts`, each module's objects of the functions it keeps
followed by its buffers, where the stack is the entry function's recorded stack. -/
theorem objectCObj_inv {T : Tgt} {ms : List Out} {o : Obj} {stack : Nat}
    (h : objectCObj T ms = .ok (o, stack)) :
    linkChecks T ms = .ok () ∧ ∃ (ms' : List Out) (main : Nat),
      (ms' = ms ∨ orderOuts ms = .ok ms') ∧ (idxOf (fnsOf ms'))[entrySym]? = some main ∧
      o = Obj.concat (ms'.flatMap fun m =>
        m.cObjs.filter (fun ob => ob.symbols.any fun sy =>
          keptIn (idxOf (fnsOf ms')) (markedAt (reachMarks (fcOf (fnsOf ms')) main)) sy.name) ++
          [m.dobj]) ∧
      stack = (((fnsOf ms')[main]?).map (·.1.stack)).getD 0 := by
  unfold objectCObj at h
  -- the checks before the order
  cases hl : linkChecks T ms with
  | error e => simp [hl, bind, Except.bind] at h
  | ok u =>
  cases u
  refine ⟨rfl, ?_⟩
  -- the rest reads the modules in link order
  have rest : ∀ ms' : List Out, (ms' = ms ∨ orderOuts ms = .ok ms') →
      (do
        let fns := fnsOf ms'
        let idx := idxOf fns
        let some main := idx[entrySym]? | throw "link: no entry function"
        let fc := fcOf fns
        let keep := markedAt (reachMarks fc main)
        unless keepFcOk fc keep main do throw "link: a function calls one that comes after it"
        let kept := keptIn idx keep
        let objs := ms'.flatMap fun m =>
          m.cObjs.filter (fun ob => ob.symbols.any fun sy => kept sy.name) ++ [m.dobj]
        unless Link.namesNodup (objs.flatMap fun ob => ob.symbols.map (·.name)) do
          throw "link: two objects define one name"
        pure (Obj.concat objs, ((fns[main]?).map (·.1.stack)).getD 0) :
        Except String (Obj × Nat)) = .ok (o, stack) → ∃ (ms' : List Out) (main : Nat),
      (ms' = ms ∨ orderOuts ms = .ok ms') ∧ (idxOf (fnsOf ms'))[entrySym]? = some main ∧
      o = Obj.concat (ms'.flatMap fun m =>
        m.cObjs.filter (fun ob => ob.symbols.any fun sy =>
          keptIn (idxOf (fnsOf ms')) (markedAt (reachMarks (fcOf (fnsOf ms')) main)) sy.name) ++
          [m.dobj]) ∧
      stack = (((fnsOf ms')[main]?).map (·.1.stack)).getD 0 := fun ms' hord h' => by
    cases hm : (idxOf (fnsOf ms'))[entrySym]? with
    | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at h'
    | some main =>
    simp only [hm] at h'
    split at h' <;> try (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h'; done)
    split at h' <;> try (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h'; done)
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
    exact ⟨ms', main, hord, hm, h'.1.symm, h'.2.symm⟩
  by_cases hio : inOrder ms (ownerIn ms) = true
  · simp only [hl, hio, ite_true, bind, Except.bind, pure, Except.pure] at h
    exact rest ms (.inl rfl) h
  · simp only [hl, hio, Bool.false_eq_true, ite_false, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i ms' ho
      exact rest ms' (.inr ho) h

end Millipede.Mod
