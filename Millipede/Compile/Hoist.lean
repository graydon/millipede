module

public import Millipede.Compile.Flat
public import Std.Data.HashMap

@[expose] public section

/-!
# The table form of Flat

A Flat call carries its callee's code, so a Flat program holds one copy of a callee for every
call site. The table form holds each callee once. A program in table form is a list of functions,
each with a name, a declared frame size, a body and the operands it returns, together with a main
statement and the main frame's size. Its statements are Flat's, except that a call names a
function of the table by its index. Every call in the body of function `g` names a function before
`g`, so callees come before their callers and there is no recursion.

`hoist fp` makes the table form of a Flat program. It walks the program in execution order, and at a
call it first hoists the callee's body, which adds the body's own callees to the table, and then
adds the callee. When an equal function is already in the table, the call names that one instead, so
two call sites share a function exactly when their callees have the same name, frame, memory need,
hoisted body and return operands. `Prog.Down` states the order of the table, and `hoist_down` proves
it of every hoisted program.

A function of the table is then named after its callee. A callee whose name only one function
carries keeps it, and when several functions carry one name, which happens when one callee is
lowered at sites that put its result in different places, each is named `n#h` with `h` a hash of
the function and its callees. A function's name therefore depends only on the program's functions
of that name and not on the order in which the program reaches them. The assembler refuses two
functions with one name, so a collision of hashes stops the compile.

`hoistFast` computes `hoist` with a hash map from each function to its index, so that a call site
costs time proportional to its callee's hoisted size. A `@[csimp]` lemma proves it equal to `hoist`,
so compiled code runs it while proofs and kernel evaluation see the list version.
-/

namespace Millipede.Flat.Tab

/-- Statements of the table form, which are Flat's statements with calls that name a function of
the table. -/
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | mov (x : Nat) (a : Operand)
  | bin (op : BinOp) (x : Nat) (a b : Operand)
  | load (w : Width) (x : Nat) (a : Operand) (off : UInt64)
  | store (w : Width) (a : Operand) (off : UInt64) (b : Operand)
  | ite (c : Operand) (t e : Stmt)
  | while (pre : Stmt) (c : Operand) (body : Stmt)
  /-- Calls function `g` of the table with the argument words `args`, and its return operands go
  to the caller's slots `dst, dst+1, …`. -/
  | call (g : Nat) (args : List Operand) (dst : Nat)
  | ext (sym : String) (noreturn : Bool) (x : Nat) (args : List ExtArg) (c : Option Nat := none)
  | tick (t : Tick)
  | base (x : Nat)
  | block (x : Nat)
deriving Repr, Inhabited, DecidableEq

/-- A function of the table: its name, its declared frame size in words, the number of bytes
from its base pointer that it and its callees use, its body, the operands it returns, which
are evaluated in its frame, and the number of argument words that every call of it passes, which
are the fixed words and then its word parameters, and the size in bytes of its own block. -/
structure Fn where
  name : String
  frame : Nat
  mem : Nat
  body : Stmt
  ret : List Operand
  words : Nat
  /-- the bytes of the function's own block -/
  data : Nat
deriving Repr, Inhabited, DecidableEq

/-- A program in table form: the functions, the main statement and the main frame's size. -/
structure Prog where
  funs : List Fn
  main : Stmt
  frame : Nat
deriving Repr, Inhabited, DecidableEq

/-- Every call in `s` names a function below `n`. -/
def Stmt.CallsBelow : Stmt → Nat → Prop
  | .seq a b, n | .ite _ a b, n | .while a _ b, n => a.CallsBelow n ∧ b.CallsBelow n
  | .call g _ _, n => g < n
  | _, _ => True

theorem Stmt.CallsBelow.mono : ∀ {s : Stmt} {m n : Nat}, s.CallsBelow m → m ≤ n → s.CallsBelow n
  | .seq .., _, _, h, hl | .ite .., _, _, h, hl | .while .., _, _, h, hl =>
    ⟨h.1.mono hl, h.2.mono hl⟩
  | .call .., _, _, h, hl => Nat.lt_of_lt_of_le h hl
  | .skip, _, _, _, _ | .mov .., _, _, _, _ | .bin .., _, _, _, _ | .load .., _, _, _, _
  | .store .., _, _, _, _ | .ext .., _, _, _, _ | .tick _, _, _, _, _
  | .base _, _, _, _, _ | .block _, _, _, _, _ => trivial

/-- Every call in the body of function `i` of `fs` names a function below `i`. -/
abbrev Down (fs : List Fn) : Prop := ∀ (i : Nat) (e : Fn), fs[i]? = some e → e.body.CallsBelow i

/-- The functions of `tp` come before their callers, and `main` calls only functions of the
table. -/
def Prog.Down (tp : Prog) : Prop := Tab.Down tp.funs ∧ tp.main.CallsBelow tp.funs.length

/-! ## Hoisting -/

/-- The index of the first function of `fs` equal to `fn`, if there is one. -/
def findFn (fn : Fn) : List Fn → Option Nat
  | [] => none
  | f :: fs => if f = fn then some 0 else (findFn fn fs).map (· + 1)

/-- The index of `fn` in `fs` extended by `fn`, where `fn` is appended only when no equal function
is already in `fs`. -/
def addFn (fn : Fn) (fs : List Fn) : Nat × List Fn :=
  match findFn fn fs with
  | some g => (g, fs)
  | none => (fs.length, fs ++ [fn])

/-- Hoists the callees of a Flat statement into the functions `fs`, giving the statement in table
form and `fs` extended by the callees. -/
def hoistS : Flat.Stmt → List Fn → Stmt × List Fn
  | .skip, fs => (.skip, fs)
  | .seq a b, fs =>
    let ra := hoistS a fs
    let rb := hoistS b ra.2
    (.seq ra.1 rb.1, rb.2)
  | .mov x a, fs => (.mov x a, fs)
  | .bin op x a b, fs => (.bin op x a b, fs)
  | .load w x a off, fs => (.load w x a off, fs)
  | .store w a off b, fs => (.store w a off b, fs)
  | .ite c t e, fs =>
    let rt := hoistS t fs
    let re := hoistS e rt.2
    (.ite c rt.1 re.1, re.2)
  | .while pre c body, fs =>
    let rp := hoistS pre fs
    let rb := hoistS body rp.2
    (.while rp.1 c rb.1, rb.2)
  | .call name fr mem body ret args d data, fs =>
    let rb := hoistS body fs
    let r := addFn ⟨name, fr, mem, rb.1, ret, args.length, data⟩ rb.2
    (.call r.1 args d, r.2)
  | .ext sym nr x args c, fs => (.ext sym nr x args c, fs)
  | .tick t, fs => (.tick t, fs)
  | .base x, fs => (.base x, fs)
  | .block x, fs => (.block x, fs)

/-- The statement with every call's callee `g` renamed to `f g`. -/
def Stmt.mapCalls (f : Nat → Nat) : Stmt → Stmt
  | .seq a b => .seq (a.mapCalls f) (b.mapCalls f)
  | .ite c t e => .ite c (t.mapCalls f) (e.mapCalls f)
  | .while pre c body => .while (pre.mapCalls f) c (body.mapCalls f)
  | .call g args d => .call (f g) args d
  | s => s

deriving instance Hashable for Operand
deriving instance Hashable for BinOp
deriving instance Hashable for Width
deriving instance Hashable for Tick
deriving instance Hashable for ExtArg
deriving instance Hashable for Stmt
deriving instance Hashable for Fn

/-- The hash of each function of `fs`, computed with each call naming the hash of its callee
instead of its index, so that it depends only on the function and its callees. -/
def fnHashes (fs : List Fn) : Array UInt64 :=
  fs.foldl (fun hs f => hs.push (hash { f with body := f.body.mapCalls fun g => (hs[g]?.getD 0).toNat })) #[]

/-- The table name of each function of `fs`. A callee name that only one function carries is its
name, and each function of a callee name that several carry is named `n#h`, where `h` is the
function's hash in hexadecimal. -/
def fnNames (fs : List Fn) : Array String :=
  let counts : Std.HashMap String Nat := fs.foldl (fun m f => m.insert f.name (m.getD f.name 0 + 1)) {}
  let hs := fnHashes fs
  fs.toArray.mapIdx fun i f => if counts.getD f.name 0 > 1 then
    f.name ++ "#" ++ String.ofList (Nat.toDigits 16 (hs[i]?.getD 0).toNat) else f.name

/-- Names the functions `fs` by `fnNames`. -/
def nameFns (fs : List Fn) : List Fn :=
  let ns := fnNames fs
  fs.mapIdx fun i f => { f with name := ns[i]?.getD f.name }

end Tab

/-- The table form of a Flat program, with its callees hoisted and named. -/
def hoist (fp : Prog) : Tab.Prog :=
  let r := Tab.hoistS fp.main []
  ⟨Tab.nameFns r.2, r.1, fp.frame⟩

namespace Tab

/-! ## Laws -/

theorem findFn_get (fn : Fn) : ∀ (fs : List Fn) (g : Nat), findFn fn fs = some g → fs[g]? = some fn
  | [], _, h => by cases h
  | f :: fs, g, h => by
    unfold findFn at h
    split at h
    · cases h; simp_all
    · obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using findFn_get fn fs g' hg'

/-- `addFn` either finds `fn` at an index of `fs` and keeps `fs`, or appends it at index
`fs.length`. -/
theorem addFn_cases (fn : Fn) (fs : List Fn) :
    ((addFn fn fs).2 = fs ∧ fs[(addFn fn fs).1]? = some fn) ∨
      ((addFn fn fs).2 = fs ++ [fn] ∧ (addFn fn fs).1 = fs.length) := by
  unfold addFn
  split
  · rename_i g hg; exact .inl ⟨rfl, findFn_get fn fs g hg⟩
  · exact .inr ⟨rfl, rfl⟩

theorem addFn_prefix (fn : Fn) (fs : List Fn) : fs <+: (addFn fn fs).2 := by
  rcases addFn_cases fn fs with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem addFn_get (fn : Fn) (fs : List Fn) : (addFn fn fs).2[(addFn fn fs).1]? = some fn := by
  rcases addFn_cases fn fs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁]
  · exact h₂
  · rw [h₂]; simp

/-- Hoisting only appends functions. -/
theorem hoistS_prefix : ∀ (s : Flat.Stmt) (fs : List Fn), fs <+: (hoistS s fs).2
  | .seq a b, fs | .ite _ a b, fs | .while a _ b, fs =>
    (hoistS_prefix a fs).trans (hoistS_prefix b _)
  | .call _ _ _ body _ _ _ _, fs => (hoistS_prefix body fs).trans (addFn_prefix _ _)
  | .skip, _ | .mov .., _ | .bin .., _ | .load .., _ | .store .., _ | .ext .., _ | .tick _, _
  | .base _, _ | .block _, _ =>
    List.prefix_refl _

/-- Adding a function whose calls name functions of `fs` keeps the table in order, and the
function's calls name functions below its index. -/
theorem addFn_down (fn : Fn) (fs : List Fn) (h : Down fs) (hc : fn.body.CallsBelow fs.length) :
    Down (addFn fn fs).2 ∧ fn.body.CallsBelow (addFn fn fs).1 ∧
      (addFn fn fs).1 < (addFn fn fs).2.length := by
  rcases addFn_cases fn fs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁]
  · exact ⟨h, h _ fn h₂, (List.getElem?_eq_some_iff.1 h₂).1⟩
  · rw [h₂]
    refine ⟨fun i f hi => ?_, hc, by simp⟩
    rw [List.getElem?_append] at hi
    split at hi
    · exact h i f hi
    · rename_i hlt
      simp only [List.getElem?_singleton] at hi
      split at hi
      · cases hi; rename_i he; exact hc.mono (by omega)
      · cases hi

/-- Hoisting keeps the table in order, and the hoisted statement calls only functions of the
table. -/
theorem hoistS_down : ∀ (s : Flat.Stmt) (fs : List Fn), Down fs →
    Down (hoistS s fs).2 ∧ (hoistS s fs).1.CallsBelow (hoistS s fs).2.length
  | .seq a b, fs, h | .ite _ a b, fs, h | .while a _ b, fs, h => by
    have ha := hoistS_down a fs h
    have hb := hoistS_down b _ ha.1
    exact ⟨hb.1, ha.2.mono (hoistS_prefix b _).length_le, hb.2⟩
  | .call name fr mem body ret args d data, fs, h => by
    have hb := hoistS_down body fs h
    have ha := addFn_down ⟨name, fr, mem, (hoistS body fs).1, ret, args.length, data⟩ _ hb.1 hb.2
    exact ⟨ha.1, by simpa only [hoistS, Stmt.CallsBelow] using ha.2.2⟩
  | .skip, _, h | .mov .., _, h | .bin .., _, h | .load .., _, h | .store .., _, h
  | .ext .., _, h | .tick _, _, h | .base _, _, h | .block _, _, h => ⟨h, trivial⟩

theorem nameFns_length (fs : List Fn) : (nameFns fs).length = fs.length := by
  simp [nameFns]

/-- Naming changes only the names of the functions. -/
theorem nameFns_get (fs : List Fn) (i : Nat) (e : Fn) (h : fs[i]? = some e) :
    ∃ n, (nameFns fs)[i]? = some { e with name := n } :=
  ⟨(fnNames fs)[i]?.getD e.name, by simp [nameFns, List.getElem?_mapIdx, h]⟩

/-- The functions of a hoisted program come before their callers. -/
theorem hoist_down (fp : Flat.Prog) : (hoist fp).Down := by
  obtain ⟨h1, h2⟩ := hoistS_down fp.main [] (fun _ _ h => by simp at h)
  refine ⟨fun i e hi => ?_, by simpa [hoist, nameFns_length] using h2⟩
  have hl : i < (hoistS fp.main []).2.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simpa [hoist, nameFns_length] using this
  obtain ⟨n, hn⟩ := nameFns_get _ i _ (List.getElem?_eq_getElem hl)
  simp only [hoist] at hi
  rw [hn] at hi; cases hi
  exact (h1 i _ (List.getElem?_eq_getElem hl) : Stmt.CallsBelow _ _)

/-! ## Compiled evaluation -/

/-- The functions made so far, with the index of each. -/
structure FnTab where
  fns : Array Fn
  idx : Std.HashMap Fn Nat

/-- The table holds the index at which `findFn` finds each function. -/
def FnTab.Good (t : FnTab) : Prop := ∀ fn, t.idx[fn]? = findFn fn t.fns.toList

/-- `addFn` on a table. -/
def addFnT (fn : Fn) (t : FnTab) : Nat × FnTab :=
  match t.idx[fn]? with
  | some g => (g, t)
  | none => (t.fns.size, ⟨t.fns.push fn, t.idx.insert fn t.fns.size⟩)

/-- `hoistS` on a table. -/
def hoistT : Flat.Stmt → FnTab → Stmt × FnTab
  | .skip, t => (.skip, t)
  | .seq a b, t =>
    let ra := hoistT a t
    let rb := hoistT b ra.2
    (.seq ra.1 rb.1, rb.2)
  | .mov x a, t => (.mov x a, t)
  | .bin op x a b, t => (.bin op x a b, t)
  | .load w x a off, t => (.load w x a off, t)
  | .store w a off b, t => (.store w a off b, t)
  | .ite c th el, t =>
    let rt := hoistT th t
    let re := hoistT el rt.2
    (.ite c rt.1 re.1, re.2)
  | .while pre c body, t =>
    let rp := hoistT pre t
    let rb := hoistT body rp.2
    (.while rp.1 c rb.1, rb.2)
  | .call name fr mem body ret args d data, t =>
    let rb := hoistT body t
    let r := addFnT ⟨name, fr, mem, rb.1, ret, args.length, data⟩ rb.2
    (.call r.1 args d, r.2)
  | .ext sym nr x args c, t => (.ext sym nr x args c, t)
  | .tick tk, t => (.tick tk, t)
  | .base x, t => (.base x, t)
  | .block x, t => (.block x, t)

theorem findFn_append (fn f : Fn) : ∀ fs : List Fn,
    findFn fn (fs ++ [f]) = (findFn fn fs).or (if f = fn then some fs.length else none)
  | [] => by simp [findFn]
  | f' :: fs => by
    simp only [List.cons_append, findFn, List.length_cons]
    split
    · rfl
    · rw [findFn_append fn f fs]
      cases findFn fn fs <;> simp only [Option.map_none, Option.map_some, Option.none_or,
        Option.some_or] <;> split <;> rfl

theorem addFnT_spec (fn : Fn) (t : FnTab) (h : t.Good) :
    (addFnT fn t).1 = (addFn fn t.fns.toList).1 ∧
      (addFnT fn t).2.fns.toList = (addFn fn t.fns.toList).2 ∧ (addFnT fn t).2.Good := by
  unfold addFnT addFn
  rw [h fn]
  cases hn : findFn fn t.fns.toList with
  | some g => exact ⟨rfl, rfl, h⟩
  | none =>
    refine ⟨by simp, by simp, fun fn' => ?_⟩
    simp only [Array.toList_push, findFn_append, Std.HashMap.getElem?_insert, beq_iff_eq,
      Array.length_toList]
    by_cases he : fn = fn'
    · subst he; simp [hn]
    · simp only [he, ite_false, h fn', Option.or_none]

theorem hoistT_spec : ∀ (s : Flat.Stmt) (t : FnTab), t.Good →
    (hoistT s t).1 = (hoistS s t.fns.toList).1 ∧
      (hoistT s t).2.fns.toList = (hoistS s t.fns.toList).2 ∧ (hoistT s t).2.Good
  | .skip, _, h | .mov .., _, h | .bin .., _, h | .load .., _, h
  | .store .., _, h | .ext .., _, h | .tick _, _, h | .base _, _, h | .block _, _, h => ⟨rfl, rfl, h⟩
  | .seq a b, t, h | .ite _ a b, t, h | .while a _ b, t, h => by
    obtain ⟨a1, a2, a3⟩ := hoistT_spec a t h
    obtain ⟨b1, b2, b3⟩ := hoistT_spec b _ a3
    simp only [hoistT, hoistS]
    rw [a1, b1, b2, a2]; exact ⟨rfl, rfl, b3⟩
  | .call name fr mem body ret args d data, t, h => by
    obtain ⟨a1, a2, a3⟩ := hoistT_spec body t h
    obtain ⟨b1, b2, b3⟩ := addFnT_spec ⟨name, fr, mem, (hoistT body t).1, ret, args.length, data⟩ _ a3
    simp only [hoistT, hoistS]
    rw [a1] at b1 b2 b3 ⊢
    rw [b1, b2, a2]; exact ⟨rfl, rfl, b3⟩

/-! ## Hoisting against a longer table

Hoisting a statement against a table that already holds every function the statement adds gives
the same statement and leaves the table as it is. The table lowering relies on this to reuse a
callee's index without lowering it again. -/

/-- The first index of a function stays its first index when the table is extended. -/
theorem findFn_prefix (fn : Fn) : ∀ {L L' : List Fn} {g : Nat}, findFn fn L = some g → L <+: L' →
    findFn fn L' = some g
  | [], _, _, h, _ => by cases h
  | f :: L, L', g, h, ⟨M, hM⟩ => by
    subst hM
    simp only [findFn, List.cons_append] at h ⊢
    by_cases hf : f = fn
    · simpa [hf] using h
    · simp only [hf, ite_false] at h ⊢
      obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [findFn_prefix fn hg' (List.prefix_append L M)]; rfl

/-- After `addFn`, the function is found first at the index `addFn` gave. -/
theorem findFn_addFn (fn : Fn) (fs : List Fn) : findFn fn (addFn fn fs).2 = some (addFn fn fs).1 := by
  unfold addFn
  split
  · assumption
  · rename_i h; simp [findFn_append, h]

theorem addFn_of_findFn {fn : Fn} {fs : List Fn} {g : Nat} (h : findFn fn fs = some g) :
    addFn fn fs = (g, fs) := by
  simp [addFn, h]

/-- Hoisting against a table that extends both the starting table and the table that hoisting
made gives the same statement and adds nothing. -/
theorem hoistS_ext : ∀ (s : Flat.Stmt) {fs fs' : List Fn}, fs <+: fs' → (hoistS s fs).2 <+: fs' →
    hoistS s fs' = ((hoistS s fs).1, fs')
  | .seq a b, fs, fs', h1, h2 | .ite _ a b, fs, fs', h1, h2 | .while a _ b, fs, fs', h1, h2 => by
    have ha := hoistS_ext a h1 ((hoistS_prefix b _).trans h2)
    have hb := hoistS_ext b ((hoistS_prefix b _).trans h2) h2
    simp only [hoistS, ha, hb]
  | .call name fr mem body ret args d data, fs, fs', h1, h2 => by
    have hp : (hoistS body fs).2 <+: fs' := (addFn_prefix _ _).trans h2
    have hb := hoistS_ext body h1 hp
    simp only [hoistS] at h2 ⊢
    rw [hb, addFn_of_findFn (findFn_prefix _ (findFn_addFn _ _) h2)]
  | .skip, _, _, _, _ | .mov .., _, _, _, _ | .bin .., _, _, _, _ | .load .., _, _, _, _
  | .store .., _, _, _, _ | .ext .., _, _, _, _ | .tick _, _, _, _, _
  | .base _, _, _, _, _ | .block _, _, _, _, _ => rfl

end Tab

/-- `hoist` on a table. -/
def hoistFast (fp : Prog) : Tab.Prog :=
  let r := Tab.hoistT fp.main ⟨#[], ∅⟩
  ⟨Tab.nameFns r.2.fns.toList, r.1, fp.frame⟩

@[csimp] theorem hoist_eq_fast : @hoist = @hoistFast := by
  funext fp
  obtain ⟨h1, h2, -⟩ := Tab.hoistT_spec fp.main ⟨#[], ∅⟩ (fun fn => by simp [Tab.findFn])
  simp only [hoist, hoistFast, ← h1, ← h2]

end Millipede.Flat
