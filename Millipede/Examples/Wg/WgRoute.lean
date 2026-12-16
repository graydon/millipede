module

public import Millipede.Meta

/-!
# The routing table of the WireGuard peer

WireGuard routes by cryptokey: each peer's `AllowedIPs` lists the networks it may send from, and a
packet read from the device goes to the peer whose network holds its destination with the longest
prefix. `Routes` holds every peer's networks in one table of `maxRoutes` entries, IPv4 and IPv6
alike. An entry is an address of 128 bits in two words, `hi` and `lo`, a mask of the same shape,
the prefix's length, the peer's slot and whether it is an IPv6 network. An IPv4 network keeps its
address and mask in the low 32 bits of `lo`, with `hi` and `mhi` zero.

`addRoute` adds a network, computing its mask from the prefix's length, and `dstKey` and
`srcKey` read the destination and source address of an IPv4 or IPv6 packet as a `Key`.

`lookup` gives the peer of the network that holds an address with the longest prefix, and its
contract is the headline of this module: either no network of the table's model `Routes.toList`
holds the address and the result is `noPeer`, or the result is the peer of the route that
`Longest` picks, the first of the matching routes whose prefix no other matching route exceeds.
`Route.Matches` reads a match as the address under the network's mask being the network's
address. The loop keeps `Scanned`, the best route among the entries scanned so far, and
`scanned_take` and `scanned_skip` prove that each entry keeps it, over the model alone;
`lookup_of_scanned` gives the contract once every entry is scanned. `Longest.unique` says the
route is determined. The masks `addRoute` computes and the addresses `dstKey` and `srcKey` read are
tested against boringtun, not proved.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede

/-- The number of entries of the routing table. -/
public abbrev maxRoutes : Nat := 64

/-- The slot that no peer has, which a lookup gives when no network holds an address. -/
public abbrev noPeer : Nat := 255

/-- The networks of every peer. This is data. -/
public structure Routes where
  /-- the high 64 bits of each network's address, 0 for IPv4 -/
  hi : Arr UInt64 64
  /-- the low 64 bits of each network's address, the IPv4 address in the low 32 -/
  lo : Arr UInt64 64
  /-- the high 64 bits of each network's mask -/
  mhi : Arr UInt64 64
  /-- the low 64 bits of each network's mask -/
  mlo : Arr UInt64 64
  /-- the length of each network's prefix in bits -/
  bits : Arr UInt64 64
  /-- the slot of each network's peer -/
  peer : Arr UInt64 64
  /-- whether each network is an IPv6 network -/
  v6 : Arr Bool 64
  /-- the number of entries in use -/
  count : UInt64
  deriving Data

/-- The address of a packet, as the table compares it. This is data. -/
public structure Key where
  /-- whether the address is an IPv6 address -/
  v6 : Bool
  /-- its high 64 bits, 0 for IPv4 -/
  hi : UInt64
  /-- its low 64 bits, the IPv4 address in the low 32 -/
  lo : UInt64
  deriving Data

/-! ## The specification -/

/-- An entry of the table as the specification reads it. This is proof-only data. -/
public structure Route where
  /-- the high word of the network's address -/
  hi : UInt64
  /-- the low word of the network's address -/
  lo : UInt64
  /-- the high word of the network's mask -/
  mhi : UInt64
  /-- the low word of the network's mask -/
  mlo : UInt64
  /-- the length of the prefix in bits -/
  bits : Nat
  /-- the slot of the network's peer -/
  peer : Nat
  /-- whether the network is an IPv6 network -/
  v6 : Bool

/-- The network `r` holds the address `k`: both are of one family, and the address under the
network's mask is the network's address. -/
@[expose] public def Route.Matches (r : Route) (k : Key) : Prop :=
  r.v6 = k.v6 ∧ k.hi &&& r.mhi = r.hi ∧ k.lo &&& r.mlo = r.lo

/-- The entry `i` of the table. -/
@[expose] public def Routes.entry (t : Routes) (i : Fin 64) : Route :=
  ⟨t.hi[i], t.lo[i], t.mhi[i], t.mlo[i], t.bits[i].toNat, t.peer[i].toNat, t.v6[i]⟩

/-- The entries of the table in use, in order. -/
@[expose] public def Routes.toList (t : Routes) : List Route :=
  (List.ofFn t.entry).take t.count.toNat

/-- The route at index `i` of `routes` is the longest match of the address `k`: it holds `k`, no
route of the list that holds `k` has a longer prefix, and every route before it that holds `k` has
a shorter one, so it is the first of the longest. -/
@[expose] public def Longest (routes : List Route) (k : Key) (i : Nat) : Prop :=
  ∃ h : i < routes.length, routes[i].Matches k ∧
    (∀ j (hj : j < routes.length), routes[j].Matches k → routes[j].bits ≤ routes[i].bits) ∧
    ∀ j (hj : j < i), routes[j].Matches k → routes[j].bits < routes[i].bits

/-- The longest match of an address is unique. -/
public theorem Longest.unique {routes : List Route} {k : Key} {i j : Nat}
    (hi : Longest routes k i) (hj : Longest routes k j) : i = j := by
  obtain ⟨hil, mi, alli, firsti⟩ := hi
  obtain ⟨hjl, mj, allj, firstj⟩ := hj
  have := alli j hjl mj
  have := allj i hil mi
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := firstj i h mi; omega
  · exact h
  · have := firsti j h mj; omega

-- The mask of a prefix of `bits` bits, at most 64, in a word whose top bit is the prefix's first.
set_option mp.autoProve false in
mp def prefixMask (bits : UInt64) requires bits ≤ 64 : UInt64 :=
  if bits == 0 then 0 else 0xFFFFFFFFFFFFFFFF <<< (64 - bits)

mp prove prefixMask by
  mp_vcgen
  all_goals
    (try simp only [prefixMask.Pre, prefixMask.Post, UInt64.toNat_sub,
      UInt64.reduceToNat, Scalar.toNat_u64, beq_iff_eq] at *)
    first | done | exact True.intro | omega | grind

-- Add the network of the first `bits` bits of the address `hi`, `lo` for the peer in slot `peer`:
-- false when the table is full or the prefix is longer than the address.
set_option mp.autoProve false in
public mp def addRoute (t : &mut Routes) (v6 : Bool) (hi : UInt64) (lo : UInt64) (bits : UInt64)
    (peer : UInt64) : Bool := do
  if t.count ≥ 64 then
    return false
  if v6 && bits > 128 || !v6 && bits > 32 then
    return false
  let mut mhi : UInt64 := 0
  let mut mlo : UInt64 := 0
  if v6 then
    if bits ≥ 64 then
      mhi := 0xFFFFFFFFFFFFFFFF
      mlo := prefixMask (bits - 64)
    else
      mhi := prefixMask bits
  else
    mlo := prefixMask bits >>> 32
  let k := t.count.toUsize
  t.hi[k] := hi &&& mhi
  t.lo[k] := lo &&& mlo
  t.mhi[k] := mhi
  t.mlo[k] := mlo
  t.bits[k] := bits
  t.peer[k] := peer
  t.v6[k] := v6
  t.count := t.count + 1
  return true

mp prove addRoute by
  mp_vcgen
  all_goals
    (try simp only [addRoute.Pre, addRoute.Post, prefixMask.Pre, Bool.false_eq_true,
      Bool.not_eq_true', UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub,
      UInt64.reduceToNat, Scalar.toNat_u64, Scalar.bound_u64, sizeMax] at *)
    first | done | exact True.intro | omega | grind

/-! ## Looking an address up -/

/-- What the scan of the first `n` entries has found: no route among them holds `k` and the peer
is `noPeer`, or `best` and `bestBits` are the peer and prefix length of the route at some index
`i` before `n` that holds `k`, has the longest prefix among them, and is the first such. This is
the loop invariant of `lookup`, over the table's model. -/
@[expose] public def Scanned (t : Routes) (k : Key) (n : Nat) (found : Bool) (best bestBits : UInt64) :
    Prop :=
  (found = false → best.toNat = noPeer ∧
    ∀ j (hj : j < t.toList.length), j < n → ¬ t.toList[j].Matches k) ∧
  (found = true → ∃ i, ∃ hi : i < t.toList.length, i < n ∧ t.toList[i].Matches k ∧
    (∀ j (hj : j < t.toList.length), j < n → t.toList[j].Matches k →
      t.toList[j].bits ≤ t.toList[i].bits) ∧
    (∀ j (hj : j < i), t.toList[j].Matches k → t.toList[j].bits < t.toList[i].bits) ∧
    best.toNat = t.toList[i].peer ∧ bestBits.toNat = t.toList[i].bits)

/-- The table's model has an entry for each entry in use, at most 64. -/
@[simp] public theorem Routes.length_toList (t : Routes) :
    t.toList.length = min t.count.toNat 64 := by
  simp [Routes.toList, Nat.min_comm]

/-- The model's route `j` is the table's entry `j`. -/
@[simp] public theorem Routes.getElem_toList (t : Routes) (j : Nat) (h : j < t.toList.length) :
    t.toList[j] = t.entry ⟨j, by simp at h; omega⟩ := by
  simp only [Routes.toList, List.getElem_take, List.getElem_ofFn]

/-- Before any entry is scanned, nothing is found. -/
theorem scanned_zero (t : Routes) (k : Key) : Scanned t k 0 false 255 0 :=
  ⟨fun _ => ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩, fun h => absurd h (by simp)⟩

/-- An entry in use that holds `k` with a longer prefix than the best so far, or the first that
holds it, becomes the best. -/
theorem scanned_take {t : Routes} {k : Key} {n : Nat} {found : Bool} {best bestBits : UInt64}
    (inv : Scanned t k n found best bestBits) (hn : n < 64) (inUse : n < t.count.toNat)
    (holds : (t.entry ⟨n, hn⟩).Matches k)
    (longer : found = false ∨ bestBits.toNat < (t.entry ⟨n, hn⟩).bits) :
    Scanned t k (n + 1) true t.peer[n] t.bits[n] := by
  have hlen : n < t.toList.length := by simp; omega
  refine ⟨fun h => absurd h (by simp), fun _ => ⟨n, hlen, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using holds
  · -- a route before `n` that holds `k` is no longer than the best, which is shorter than `n`
    intro j hj hjn hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · cases found with
      | false => exact absurd hm (inv.1 rfl |>.2 j hj hjn)
      | true =>
        obtain ⟨i, hi, -, -, all, -, -, hbits⟩ := inv.2 rfl
        have := all j hj hjn hm
        have := longer.resolve_left (by simp)
        simp only [Routes.getElem_toList, Routes.entry] at *
        omega
    · exact Nat.le_refl _
  · intro j hjn hm
    have hj : j < t.toList.length := by omega
    cases found with
    | false => exact absurd hm (inv.1 rfl |>.2 j hj hjn)
    | true =>
      obtain ⟨i, hi, -, -, all, -, -, hbits⟩ := inv.2 rfl
      have := all j hj (by omega) hm
      have := longer.resolve_left (by simp)
      simp only [Routes.getElem_toList, Routes.entry] at *
      omega
  · simp [Routes.entry]
  · simp [Routes.entry]

/-- An entry that is not in use, does not hold `k`, or holds it with a prefix no longer than the
best so far's leaves the best as it was. -/
theorem scanned_skip {t : Routes} {k : Key} {n : Nat} {found : Bool} {best bestBits : UInt64}
    (inv : Scanned t k n found best bestBits) (hn : n < 64)
    (skip : n < t.count.toNat → (t.entry ⟨n, hn⟩).Matches k →
      found = true ∧ (t.entry ⟨n, hn⟩).bits ≤ bestBits.toNat) :
    Scanned t k (n + 1) found best bestBits := by
  refine ⟨fun h => ⟨(inv.1 h).1, fun j hj hjn hm => ?_⟩, fun h => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · exact (inv.1 h).2 j hj hjn hm
    · have := skip (by simp at hj; omega) (by simpa using hm)
      simp [h] at this
  · obtain ⟨i, hi, hin, hm, all, first, hpeer, hbits⟩ := inv.2 h
    refine ⟨i, hi, by omega, hm, fun j hj hjn hmj => ?_, first, hpeer, hbits⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · exact all j hj hjn hmj
    · have := (skip (by simp at hj; omega) (by simpa using hmj)).2
      simp only [Routes.getElem_toList, Routes.entry] at *
      omega

/-- The scan of every entry gives the contract of `lookup`: nothing found, or the peer of the
first longest match. -/
theorem lookup_of_scanned {t : Routes} {k : Key} {found : Bool} {best bestBits : UInt64}
    (inv : Scanned t k 64 found best bestBits) :
    (best.toNat = noPeer ∧ ∀ r ∈ t.toList, ¬ r.Matches k) ∨
      ∃ i, ∃ hi : i < t.toList.length, Longest t.toList k i ∧ best.toNat = t.toList[i].peer := by
  cases found with
  | false =>
    refine Or.inl ⟨(inv.1 rfl).1, fun r hr hm => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact (inv.1 rfl).2 j hj (by simp at hj; omega) hm
  | true =>
    obtain ⟨i, hi, -, hm, all, first, hpeer, -⟩ := inv.2 rfl
    exact Or.inr ⟨i, hi, ⟨hi, hm, fun j hj => all j hj (by simp at hj; omega), first⟩, hpeer⟩

-- The slot of the peer whose network holds `k` with the longest prefix, the first such in the
-- table, or `noPeer` when no network holds it.
set_option mp.autoProve false in
public mp def lookup (t : &Routes) (k : &Key)
    ensures (result = noPeer ∧ ∀ r ∈ t.toList, ¬ r.Matches k) ∨
      ∃ i, ∃ hi : i < t.toList.length, Longest t.toList k i ∧ result = t.toList[i].peer :
    UInt64 := do
  let mut best : UInt64 := 255
  let mut bestBits : UInt64 := 0
  let mut found := false
  for i in 0...<64 invariant pref _ => Scanned t k pref.length found' best' bestBits' do
    if i.toUInt64 < t.count && t.v6[i] == k.v6 && (k.hi &&& t.mhi[i]) == t.hi[i] &&
        (k.lo &&& t.mlo[i]) == t.lo[i] && (!found || t.bits[i] > bestBits) then
      found := true
      best := t.peer[i]
      bestBits := t.bits[i]
  return best

mp prove lookup by
  mp_vcgen
  mp_case loop_entry => exact scanned_zero t k
  -- an entry in use that holds `k`, first or with a longer prefix, becomes the best
  mp_case loop_step.i.then.then.then.then.then.then loop_step.i.then.then.then.then.else.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    refine scanned_take hinv (by omega) ?_ ?_ ?_
    · simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat'] at h_then
      omega
    · simp only [beq_iff_eq] at *
      exact ⟨by simpa [Routes.entry] using h_then_2, by simpa [Routes.entry] using h_then_3,
        by simpa [Routes.entry] using h_then_4⟩
    · simp_all [Routes.entry, UInt64.lt_iff_toNat_lt]
  -- any other entry leaves the best as it was, and the paths that contradict their tests close
  mp_case loop_step =>
    obtain ⟨rfl, hlen⟩ := Range.split_usize hsplit
    clear hsplit
    simp only [List.length_append, List.length_singleton]
    first
      | (exfalso; simp only [not_true_eq_false, Bool.false_eq_true] at *; done)
      | (exfalso; omega)
      | refine scanned_skip hinv (by omega) fun inUse holds => ?_
        simp only [Route.Matches, Routes.entry, Fin.getElem_fin] at holds ⊢
        simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', beq_iff_eq,
          Bool.not_eq_true', Bool.not_eq_false] at *
        first
          | omega
          | exact ⟨by assumption, by omega⟩
          | simp_all
  mp_case loop_exit =>
    simp only [lookup.Post, length_range_usize] at *
    exact lookup_of_scanned hinv
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; simp only [sizeMax] at *; omega)

/-! ## The addresses of a packet -/

-- The big-endian number of the four bytes at `pos` of `pkt`.
set_option mp.autoProve false in
mp def be32At (pkt : &Arr UInt8 2048) (pos : usize) requires pos + 4 ≤ 2048 : UInt64 :=
  (pkt[pos].toUInt64 <<< 24) ||| (pkt[pos + 1].toUInt64 <<< 16) |||
    (pkt[pos + 2].toUInt64 <<< 8) ||| pkt[pos + 3].toUInt64

mp prove be32At by
  mp_vcgen
  all_goals
    (try simp only [be32At.Pre, be32At.Post, UInt64.reduceToNat, Scalar.toNat_u64,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega

-- The big-endian number of the eight bytes at `pos` of `pkt`.
set_option mp.autoProve false in
mp def be64At (pkt : &Arr UInt8 2048) (pos : usize) requires pos + 8 ≤ 2048 : UInt64 :=
  (be32At (&pkt) pos <<< 32) ||| be32At (&pkt) (pos + 4)

mp prove be64At by
  mp_vcgen
  all_goals
    (try simp only [be64At.Pre, be64At.Post, be32At.Pre, UInt64.reduceToNat, Scalar.toNat_u64,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega

-- The address at `pos` of `pkt` into `k`: sixteen bytes when `v6` holds and four otherwise.
set_option mp.autoProve false in
mp def addrAt (pkt : &Arr UInt8 2048) (pos : usize) (v6 : Bool) (k : &mut Key)
    requires pos + 16 ≤ 2048 : Unit := do
  k.v6 := v6
  if v6 then
    k.hi := be64At (&pkt) pos
    k.lo := be64At (&pkt) (pos + 8)
  else
    k.hi := 0
    k.lo := be32At (&pkt) pos

mp prove addrAt by
  mp_vcgen
  all_goals
    (try simp only [addrAt.Pre, addrAt.Post, be64At.Pre, be32At.Pre, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega

-- Whether the packet of `len` bytes in `pkt` is an IPv4 packet: its version is 4 and it holds a
-- header of 20 bytes.
set_option mp.autoProve false in
mp def isV4 (pkt : &Arr UInt8 2048) (len : usize) : Bool :=
  len ≥ 20 && pkt[0] ≥ 64 && pkt[0] < 80

mp prove isV4 by
  mp_vcgen
  all_goals
    (try simp only [isV4.Pre, isV4.Post] at *)
    first | done | exact True.intro | omega

-- Whether the packet of `len` bytes in `pkt` is an IPv6 packet: its version is 6 and it holds a
-- header of 40 bytes.
set_option mp.autoProve false in
mp def isV6 (pkt : &Arr UInt8 2048) (len : usize) : Bool :=
  len ≥ 40 && pkt[0] ≥ 96 && pkt[0] < 112

mp prove isV6 by
  mp_vcgen
  all_goals
    (try simp only [isV6.Pre, isV6.Post] at *)
    first | done | exact True.intro | omega

-- The destination address of the packet of `len` bytes in `pkt` into `k`: false, with `k` as it
-- was, when the packet is neither an IPv4 nor an IPv6 packet.
set_option mp.autoProve false in
public mp def dstKey (pkt : &Arr UInt8 2048) (len : usize) (k : &mut Key) : Bool := do
  if isV4 (&pkt) len then
    addrAt (&pkt) 16 false (&mut k)
    return true
  if isV6 (&pkt) len then
    addrAt (&pkt) 24 true (&mut k)
    return true
  return false

mp prove dstKey by
  mp_vcgen
  all_goals
    (try simp only [dstKey.Pre, dstKey.Post, isV4.Pre, isV6.Pre, addrAt.Pre] at *)
    first | done | exact True.intro | omega

-- The source address of the packet of `len` bytes in `pkt` into `k`: false, with `k` as it was,
-- when the packet is neither an IPv4 nor an IPv6 packet.
set_option mp.autoProve false in
public mp def srcKey (pkt : &Arr UInt8 2048) (len : usize) (k : &mut Key) : Bool := do
  if isV4 (&pkt) len then
    addrAt (&pkt) 12 false (&mut k)
    return true
  if isV6 (&pkt) len then
    addrAt (&pkt) 8 true (&mut k)
    return true
  return false

mp prove srcKey by
  mp_vcgen
  all_goals
    (try simp only [srcKey.Pre, srcKey.Post, isV4.Pre, isV6.Pre, addrAt.Pre] at *)
    first | done | exact True.intro | omega

end Millipede.Examples.Wg

mp unit
