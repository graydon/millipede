module

public import Millipede.Compile.RefDef

@[expose] public section

/-!
# The calling convention a signature records

A caller in another module sees a function only through its signature, so the signature records
how each parameter arrives in the argument words and how the declared result comes back. A
parameter is a word, a reference or a slice (`ParamKind`). The result comes back in the returned
words, through memory at an address the caller passes as a hidden first argument word, or not at
all when it has no bytes (`RetWay`). `SigConv.ranges` reads the ranges a call lends the
function off its C argument words, and `SigConv.lent` the writable ones among them. A function that
has no `&mut` parameter and no result in memory is lent no writable range (`SigConv.lent_owned`),
and one that takes only words is lent none at all (`SigConv.ranges_words`). `RefDef.conv` reads this convention off the parameter modes and
the declared result of a function with reference parameters, and `FnDef.conv` off a function whose
parameters are all passed by value.
-/

namespace Millipede

/-- How a parameter of an export arrives in its argument words. This is data. -/
inductive ParamKind where
  /-- a scalar of one or eight bytes, zero-extended in one word -/
  | word
  /-- a reference, one word holding the address; `writable` says whether it is `&mut` -/
  | ref (writable : Bool)
  /-- a slice, one word holding the address of its first cell, whose number of cells is the word of
  the length parameter that follows it; `writable` says whether it is `&mut` -/
  | slice (writable : Bool)
deriving DecidableEq, Repr, Inhabited

/-- The number of argument words a parameter of this kind takes. -/
def ParamKind.words : ParamKind → Nat
  | .word => 1
  | .ref _ => 1
  | .slice _ => 1

/-- Whether the callee may write through a parameter of this kind. -/
def ParamKind.isMut : ParamKind → Bool
  | .word => false
  | .ref m => m
  | .slice m => m

/-- How a function hands its declared result to its caller. This is data. -/
inductive RetWay where
  /-- in the returned words, one word per slot of the result type -/
  | words
  /-- through memory: the caller passes the address of the result's bytes as a hidden first
  argument word, and the callee writes the result there and returns the address -/
  | ptr
  /-- not at all, because the result has no bytes and is not laid out in words -/
  | none
deriving DecidableEq, Repr, Inhabited

/-- The convention of a function as its signature records it: the kind of each parameter, in
parameter order, the bytes each reference parameter's referent or each slice parameter's cell
takes, how its declared result comes back, and the bytes of that result. This is data. -/
structure SigConv where
  /-- the kind of each parameter -/
  kinds : List ParamKind := []
  /-- the bytes of each parameter's referent, of one cell for a slice, and 0 for a word -/
  sizes : List Nat := []
  /-- how the declared result comes back -/
  ret : RetWay := .words
  /-- the bytes of the declared result -/
  resSize : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- The kind of each parameter of modes `modes`: an owned parameter is a word, `&t` a read-only
reference and `&mut t` a writable one, each passed as the address of its referent. This is data. -/
def RModes.paramKinds : {ps os : List Ty} → RModes ps os → List ParamKind
  | _, _, .nil => []
  | _, _, .own m => .word :: m.paramKinds
  | _, _, .shr m => .ref false :: m.paramKinds
  | _, _, .mut m => .ref true :: m.paramKinds

/-- The kind of a reference parameter of type `t`, `&mut` when `writable`: a slice when `t` is laid
out as cells, since a caller may pass a view of some of them with its length, and otherwise a
reference to the whole referent. -/
def ParamKind.ofRef (t : Ty) (writable : Bool) : ParamKind :=
  match t.data.shape with
  | .slots _ _ => .slice writable
  | _ => .ref writable

/-- The bytes a reference parameter of type `t` lends per unit of its extent: one cell's for a slice,
whose extent is a number of cells, and the whole referent's otherwise. -/
def Ty.lentUnit (t : Ty) : Nat :=
  match t.data.shape with
  | .slots _ sh => sh.size
  | _ => t.size

/-- The kind of each parameter of modes `modes` as a signature records it, parameter `j` first, where
`wq` says which owned parameters the function keeps in a frame slot: such a parameter is a word, any
other owned parameter arrives as the address of a copy that the caller makes and the function may
write, and a reference parameter has `ParamKind.ofRef` of its type. This is data. -/
def RModes.convKinds (wq : Nat → Bool) : {ps os : List Ty} → RModes ps os → Nat → List ParamKind
  | _, _, .nil, _ => []
  | _, _, .own m, j => (if wq j then .word else .ref true) :: m.convKinds wq (j + 1)
  | _, _, .shr (t := t) m, j => ParamKind.ofRef t false :: m.convKinds wq (j + 1)
  | _, _, .mut (t := t) m, j => ParamKind.ofRef t true :: m.convKinds wq (j + 1)

/-- The lent bytes per unit of each parameter of modes `modes`, parameter `j` first: 0 for an owned
parameter in a frame slot, the bytes of the copy for any other owned parameter, and `Ty.lentUnit`
for a reference parameter. -/
def RModes.convSizes (wq : Nat → Bool) : {ps os : List Ty} → RModes ps os → Nat → List Nat
  | _, _, .nil, _ => []
  | _, _, .own (t := t) m, j => (if wq j then 0 else t.size) :: m.convSizes wq (j + 1)
  | _, _, .shr (t := t) m, j => t.lentUnit :: m.convSizes wq (j + 1)
  | _, _, .mut (t := t) m, j => t.lentUnit :: m.convSizes wq (j + 1)

/-- Whether each slice among parameter kinds `ks`, listed in C order, is followed by a word, which
carries its length. -/
def ParamKind.lensFollow : List ParamKind → Bool
  | .slice _ :: .word :: ks => ParamKind.lensFollow ks
  | .slice _ :: _ => false
  | _ :: ks => ParamKind.lensFollow ks
  | [] => true

/-- The way the code of a call returns a declared result of type `r` from a function with
reference parameters: in words when `Flat.refWordRet r` holds, through the result pointer when
`Flat.resPtr r` does, and otherwise not at all. -/
def RetWay.ofRef (r : Ty) : RetWay :=
  if Flat.refWordRet r then .words else if Flat.resPtr r then .ptr else .none

/-- The convention of reference function `d`: its parameters' kinds and lent bytes from their modes
(`RModes.convKinds`), and its declared result's way. -/
def RefDef.conv (d : RefDef) : SigConv :=
  ⟨d.modes.convKinds d.body.wordParam 0, d.modes.convSizes d.body.wordParam 0, RetWay.ofRef d.ret,
    d.ret.size⟩

/-- The convention of function `f` with parameters by value: a parameter that `f` keeps in a frame
slot is a word, and any other is the address of a copy that the caller makes and `f` may write, as
a call by value passes it. The result comes back in words when `Exp.wordRet` holds of its body,
through the result pointer when it has bytes, and otherwise not at all. -/
def FnDef.conv (f : FnDef) : SigConv :=
  ⟨(List.range f.params.length).map fun j => if f.body.wordParam j then .word else .ref true,
    (List.range f.params.length).map fun j => if f.body.wordParam j then 0 else (f.params.getD j .unit).size,
    if f.body.wordRet then .words else if 0 < f.ret.size then .ptr else .none, f.ret.size⟩

/-- The ranges that parameters of kinds `ks` and sizes `ns` lend, each as an address, a number of
bytes and whether the callee may write it, read from their argument words `ws`, which hold each
parameter's words in turn: a reference lends its referent's bytes at its address, and a slice the
bytes of the cells it views, as many as the next word, its length parameter's, says. This is data. -/
def argRanges : List ParamKind → List Nat → List UInt64 → List (UInt64 × Nat × Bool)
  | k :: ks, n :: ns, ws =>
    (match k, ws with
      | .ref m, a :: _ => [(a, n, m)]
      | .slice m, a :: c :: _ => [(a, c.toNat * n, m)]
      | _, _ => []) ++ argRanges ks ns (ws.drop k.words)
  | _, _, _ => []

/-- A writable range lent by parameters comes from a writable parameter. -/
theorem argRanges_mut : ∀ {ks : List ParamKind} {ns : List Nat} {ws : List UInt64} {r : UInt64 × Nat × Bool},
    r ∈ argRanges ks ns ws → r.2.2 = true → ∃ k ∈ ks, k.isMut = true
  | [], _, _, _, h, _ => by simp [argRanges] at h
  | _ :: _, [], _, _, h, _ => by simp [argRanges] at h
  | k :: ks, n :: ns, ws, r, h, hm => by
    simp only [argRanges, List.mem_append] at h
    rcases h with h | h
    · refine ⟨k, List.mem_cons_self, ?_⟩
      rcases k with _ | m | m <;> rcases ws with _ | ⟨a, _ | ⟨c, _⟩⟩ <;>
        simp_all [ParamKind.isMut]
    · obtain ⟨k', hk', h'⟩ := argRanges_mut h hm
      exact ⟨k', List.mem_cons_of_mem _ hk', h'⟩

/-- Parameters that are all words lend no range. -/
theorem argRanges_words : ∀ {ks : List ParamKind} (ns : List Nat) (ws : List UInt64),
    (∀ k ∈ ks, k = .word) → argRanges ks ns ws = []
  | [], _, _, _ => by simp [argRanges]
  | _ :: _, [], _, _ => by simp [argRanges]
  | k :: ks, n :: ns, ws, h => by
    obtain rfl := h k List.mem_cons_self
    simpa [argRanges, ParamKind.words] using
      argRanges_words ns (ws.drop 1) fun k' hk' => h k' (List.mem_cons_of_mem _ hk')

/-- The ranges that a call of a function of convention `c` lends it, read from its C argument words
`vs`, each with whether the function may write it: the result's bytes at the address in the first
word when the result comes back through memory, writable, then the referents of the reference and
slice parameters, whose words C passes last parameter first. This is data. -/
def SigConv.ranges (c : SigConv) (vs : List UInt64) : List (UInt64 × Nat × Bool) :=
  match c.ret with
  | .ptr => (vs.headD 0, c.resSize, true) :: argRanges c.kinds.reverse c.sizes.reverse (vs.drop 1)
  | _ => argRanges c.kinds.reverse c.sizes.reverse vs

/-- Which of the argument words `ws` of parameters of kinds `ks`, listed in C order as `argRanges`
reads them, a lent range depends on: the address of a reference or a slice, and the length word
that follows a slice. This is data. -/
def argLends : List ParamKind → List Bool
  | [] => []
  | .slice _ :: _ :: ks => true :: true :: argLends ks
  | k :: ks => (k != .word) :: argLends ks

/-- Parameters that are all words lend through no argument word. -/
theorem argLends_words : ∀ {ks : List ParamKind}, (∀ k ∈ ks, k = .word) → ∀ i : Nat, (argLends ks)[i]?.getD false = false
  | [], _, i => by simp [argLends]
  | k :: ks, h, i => by
    obtain rfl := h k List.mem_cons_self
    cases i <;> simp [argLends, argLends_words (fun k hk => h k (List.mem_cons_of_mem _ hk)) _]

/-- Whether C argument word `i` of a call of a function of convention `c` is one that a lent range
depends on: the result's address when the result comes back through memory, and otherwise as
`argLends` says of the parameters, whose words C passes last parameter first. This is data. -/
def SigConv.lendsAt (c : SigConv) (i : Nat) : Bool :=
  match c.ret with
  | .ptr => (true :: argLends c.kinds.reverse)[i]?.getD false
  | _ => (argLends c.kinds.reverse)[i]?.getD false

/-- The writable ranges among those a call of a function of convention `c` lends it, each as an
address and a number of bytes. This is data. -/
def SigConv.lent (c : SigConv) (vs : List UInt64) : List (UInt64 × Nat) :=
  (c.ranges vs).filterMap fun r => if r.2.2 then some (r.1, r.2.1) else none

/-- The read-only ranges among those a call of a function of convention `c` lends it, each as an
address and a number of bytes. This is data. -/
def SigConv.shared (c : SigConv) (vs : List UInt64) : List (UInt64 × Nat) :=
  (c.ranges vs).filterMap fun r => if r.2.2 then none else some (r.1, r.2.1)

/-- A function of convention `c` owns all it writes: it has no `&mut` parameter and returns no
result through memory. This is proof-only evidence. -/
structure SigConv.Owned (c : SigConv) : Prop where
  /-- no parameter is writable -/
  noMut : ∀ k ∈ c.kinds, k.isMut = false
  /-- the result does not come back through memory -/
  noPtr : c.ret ≠ .ptr

/-- A function that owns all it writes is lent no writable range. -/
theorem SigConv.lent_owned {c : SigConv} (h : c.Owned) (vs : List UInt64) : c.lent vs = [] := by
  -- every range comes from a parameter, and none is writable
  have hr : ∀ r ∈ c.ranges vs, r.2.2 = false := by
    intro r hr
    cases hm : r.2.2
    · rfl
    · have hr' : r ∈ argRanges c.kinds.reverse c.sizes.reverse
          (match c.ret with | .ptr => vs.drop 1 | _ => vs) := by
        unfold SigConv.ranges at hr; cases hc : c.ret <;> simp_all; exact absurd hc h.noPtr
      obtain ⟨k, hk, hkm⟩ := argRanges_mut hr' hm
      simp [h.noMut k (List.mem_reverse.1 hk)] at hkm
  simp only [SigConv.lent, List.filterMap_eq_nil_iff]
  intro r hm; simp [hr r hm]

/-- A function of convention `c` takes only words and returns no result through memory, so a call
lends it no range at all. This is proof-only evidence. -/
structure SigConv.Words (c : SigConv) : Prop where
  /-- every parameter is a word -/
  words : ∀ k ∈ c.kinds, k = .word
  /-- the result does not come back through memory -/
  noPtr : c.ret ≠ .ptr

/-- A call of a function that takes only words lends it no range. -/
theorem SigConv.ranges_words {c : SigConv} (h : c.Words) (vs : List UInt64) : c.ranges vs = [] := by
  unfold SigConv.ranges
  cases hc : c.ret
  · exact argRanges_words _ _ fun k hk => h.words k (List.mem_reverse.1 hk)
  · exact absurd hc h.noPtr
  · exact argRanges_words _ _ fun k hk => h.words k (List.mem_reverse.1 hk)

/-- No argument word of a function that takes only words carries a lent range. -/
theorem SigConv.lendsAt_words {c : SigConv} (h : c.Words) (i : Nat) : c.lendsAt i = false := by
  have hw := argLends_words (ks := c.kinds.reverse) (fun k hk => h.words k (List.mem_reverse.1 hk)) i
  unfold SigConv.lendsAt
  cases hc : c.ret
  · exact hw
  · exact absurd hc h.noPtr
  · exact hw

/-- A call of a function that takes only words lends it no writable range. -/
theorem SigConv.lent_words {c : SigConv} (h : c.Words) (vs : List UInt64) : c.lent vs = [] := by
  simp [SigConv.lent, SigConv.ranges_words h]

/-- The default convention, of a function that the signature records nothing for, takes only words. -/
theorem SigConv.words_default : ({} : SigConv).Words := ⟨by simp, by simp⟩

/-- A function with parameters by value that keeps every parameter in a frame slot and returns its
result in words takes only words. -/
theorem FnDef.conv_words {f : FnDef} (hp : ∀ j, j < f.params.length → f.body.wordParam j = true)
    (h : f.body.wordRet = true) : f.conv.Words :=
  ⟨by simp +contextual [FnDef.conv, hp], by simp [FnDef.conv, h]⟩

end Millipede
