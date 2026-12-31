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
a shorter one, so it is the first of the longest. This is proof-only evidence. -/
public structure Longest (routes : List Route) (k : Key) (i : Nat) : Prop where
  /-- `i` is a valid index into `routes` -/
  inBounds : i < routes.length
  /-- the route at `i` matches `k` -/
  matchesKey : routes[i].Matches k
  /-- every matching route in `routes` has prefix length at most `routes[i].bits` -/
  maximal : ∀ j (hj : j < routes.length), routes[j].Matches k → routes[j].bits ≤ routes[i].bits
  /-- every earlier matching route has strictly shorter prefix length -/
  earliest : ∀ j (hj : j < i), routes[j].Matches k → routes[j].bits < routes[i].bits

/-- The longest match of an address is unique. -/
public theorem Longest.unique {routes : List Route} {k : Key} {i j : Nat}
    (hi : Longest routes k i) (hj : Longest routes k j) : i = j := by
  have hle1 := hi.maximal j hj.inBounds hj.matchesKey
  have hle2 := hj.maximal i hi.inBounds hi.matchesKey
  rcases Nat.lt_trichotomy i j with h | h | h
  · have hlt := hj.earliest i h hi.matchesKey
    omega
  · exact h
  · have hlt := hi.earliest j h hj.matchesKey
    omega

/-- Whether `addr` and `net` of width `w` bits agree on their top `bits` bits (RFC CIDR prefix match). -/
@[expose] public def prefixMatches (w net addr bits : Nat) : Prop :=
  (addr % 2 ^ w) / 2 ^ (w - bits) = (net % 2 ^ w) / 2 ^ (w - bits)

/-- Bitwise AND with the top-`bits` mask of a `w`-bit word shifts out the low `w - bits` bits. -/
private theorem and_topMask (w x bits : Nat) (hb : bits ≤ w) :
    x &&& (if bits = 0 then 0 else 2 ^ w - 2 ^ (w - bits)) =
      if bits = 0 then 0 else ((x % 2 ^ w) / 2 ^ (w - bits)) * 2 ^ (w - bits) := by
  by_cases h0 : bits = 0
  · subst h0
    simp
  · simp only [h0, ↓reduceIte]
    have hpow : 2 ^ (w - bits) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    by_cases hiw : i < w
    · have hmask : (2 ^ w - 2 ^ (w - bits)).testBit i = decide (w - bits ≤ i) := by
        have h1 : 2 ^ w - 2 ^ (w - bits) = (2 ^ bits - 1) * 2 ^ (w - bits) := by
          rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_cancel' hb]
        rw [h1, Nat.mul_comm, Nat.testBit_two_pow_mul]
        by_cases hlt : i < w - bits
        · have : ¬ (w - bits ≤ i) := by omega
          simp [this]
        · have hle : w - bits ≤ i := by omega
          have : i - (w - bits) < bits := by omega
          simp [hle, Nat.testBit_two_pow_sub_one, this]
      have hmul : (((x % 2 ^ w) / 2 ^ (w - bits)) * 2 ^ (w - bits)).testBit i =
          (decide (w - bits ≤ i) && x.testBit i) := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
        by_cases hlt : i < w - bits
        · have : ¬ (w - bits ≤ i) := by omega
          simp [this]
        · have hle : w - bits ≤ i := by omega
          simp [hle, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, hiw]
      rw [hmask, hmul, Bool.and_comm]
    · have hm_lt : 2 ^ w - 2 ^ (w - bits) < 2 ^ w := by
        have : 0 < 2 ^ (w - bits) := Nat.two_pow_pos _
        omega
      have hmul_lt : ((x % 2 ^ w) / 2 ^ (w - bits)) * 2 ^ (w - bits) < 2 ^ w := by
        have := Nat.div_mul_le_self (x % 2 ^ w) (2 ^ (w - bits))
        have := Nat.mod_lt x (Nat.two_pow_pos w)
        omega
      have hm_i : (2 ^ w - 2 ^ (w - bits)).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      have hmul_i : (((x % 2 ^ w) / 2 ^ (w - bits)) * 2 ^ (w - bits)).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmul_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hm_i, hmul_i]

/-- Shifting the 64-bit top-`bits` mask right by 32 gives the 32-bit top-`bits` mask. -/
private theorem topMask64_div_32 (bits : Nat) (hb : bits ≤ 32) :
    (if bits = 0 then 0 else 2 ^ 64 - 2 ^ (64 - bits)) / 2 ^ 32 =
      if bits = 0 then 0 else 2 ^ 32 - 2 ^ (32 - bits) := by
  by_cases h0 : bits = 0
  · subst h0
    simp
  · simp only [h0, ↓reduceIte]
    have h1 : 2 ^ 64 - 2 ^ (64 - bits) = (2 ^ 32 - 2 ^ (32 - bits)) * 2 ^ 32 := by
      rw [Nat.sub_mul, ← Nat.pow_add, ← Nat.pow_add, show 32 + 32 = 64 by rfl,
        show 32 - bits + 32 = 64 - bits by omega]
    rw [h1, Nat.mul_div_cancel _ (by decide)]

/-- Two words under `and_topMask` agree iff their top `bits` bits match. -/
private theorem and_topMask_eq_iff (w net addr bits : Nat) (hb : bits ≤ w) :
    (addr &&& (if bits = 0 then 0 else 2 ^ w - 2 ^ (w - bits))) =
      (net &&& (if bits = 0 then 0 else 2 ^ w - 2 ^ (w - bits))) ↔
      prefixMatches w net addr bits := by
  rw [and_topMask w addr bits hb, and_topMask w net bits hb]
  by_cases h0 : bits = 0
  · subst h0
    simp only [↓reduceIte, prefixMatches, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w)),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w))]
    simp
  · simp only [h0, ↓reduceIte, prefixMatches]
    constructor
    · intro h
      have := congrArg (· / 2 ^ (w - bits)) h
      simpa [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] using this
    · intro h
      rw [h]

private theorem lt_two_pow_128 {hi lo : Nat} (hhi : hi < 2 ^ 64) (hlo : lo < 2 ^ 64) :
    hi * 2 ^ 64 + lo < 2 ^ 128 := by
  have h1 : (hi + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ hhi
  have h2 : hi * 2 ^ 64 + lo < (hi + 1) * 2 ^ 64 := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hlo _
  exact Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (by decide))

private theorem hi_eq_of_div_split {a b c d m : Nat}
    (hb : b < m) (hd : d < m) (heq : a * m + b = c * m + d) : a = c := by
  rcases Nat.lt_trichotomy a c with hlt | h | hgt
  · have hle : (a + 1) * m ≤ c * m := Nat.mul_le_mul_right m hlt
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  · exact h
  · have hle : (c + 1) * m ≤ a * m := Nat.mul_le_mul_right m hgt
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega

/-- Range bounds on the two 64-bit halves of an IPv6 route and lookup address and the prefix length.
This is proof-only evidence. -/
private structure Cidr6Bounds (hi lo khi klo bits : Nat) : Prop where
  /-- upper 64 bits of the route address fit in `UInt64` -/
  hiLt : hi < 2 ^ 64
  /-- lower 64 bits of the route address fit in `UInt64` -/
  loLt : lo < 2 ^ 64
  /-- upper 64 bits of the lookup address fit in `UInt64` -/
  khiLt : khi < 2 ^ 64
  /-- lower 64 bits of the lookup address fit in `UInt64` -/
  kloLt : klo < 2 ^ 64
  /-- IPv6 prefix length is at most 128 -/
  bitsLe : bits ≤ 128

/-- Exact CIDR prefix matching for 128-bit IPv6 addresses split into `(hi, lo)`. Proved by
splitting on `bits < 64` and reducing each 64-bit half with `and_topMask_eq_iff`. -/
private theorem cidr6_matches_iff (hi lo khi klo bits : Nat)
    (hbounds : Cidr6Bounds hi lo khi klo bits) :
    (if bits < 64 then
        (khi &&& (if bits = 0 then 0 else 2 ^ 64 - 2 ^ (64 - bits))) =
          (hi &&& (if bits = 0 then 0 else 2 ^ 64 - 2 ^ (64 - bits))) ∧
        (klo &&& 0) = (lo &&& 0)
      else
        (khi &&& (2 ^ 64 - 1)) = (hi &&& (2 ^ 64 - 1)) ∧
        (klo &&& (if bits - 64 = 0 then 0 else 2 ^ 64 - 2 ^ (64 - (bits - 64)))) =
          (lo &&& (if bits - 64 = 0 then 0 else 2 ^ 64 - 2 ^ (64 - (bits - 64))))) ↔
      prefixMatches 128 (hi * 2 ^ 64 + lo) (khi * 2 ^ 64 + klo) bits := by
  have hhi := hbounds.hiLt
  have hlo := hbounds.loLt
  have hkhi := hbounds.khiLt
  have hklo := hbounds.kloLt
  have hb := hbounds.bitsLe
  simp only [prefixMatches, Nat.mod_eq_of_lt (lt_two_pow_128 hkhi hklo),
    Nat.mod_eq_of_lt (lt_two_pow_128 hhi hlo)]
  by_cases hlt : bits < 64
  · simp only [hlt, ↓reduceIte, Nat.and_zero, and_true, and_topMask_eq_iff 64 hi khi bits (by omega)]
    simp only [prefixMatches, Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hkhi]
    have hpow : 2 ^ (128 - bits) = 2 ^ 64 * 2 ^ (64 - bits) := by
      rw [← Nat.pow_add, show 64 + (64 - bits) = 128 - bits by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm khi (2 ^ 64), Nat.mul_add_div (by decide), Nat.div_eq_of_lt hklo,
      Nat.mul_comm hi (2 ^ 64), Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo]
    simp
  · simp only [hlt, ↓reduceIte]
    have hmask_all : ∀ x, x < 2 ^ 64 → x &&& (2 ^ 64 - 1) = x := fun x hx => by
      simpa [Nat.mod_eq_of_lt hx] using Nat.and_two_pow_sub_one_eq_mod x 64
    rw [hmask_all khi hkhi, hmask_all hi hhi, and_topMask_eq_iff 64 lo klo (bits - 64) (by omega)]
    simp only [prefixMatches, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hklo,
      show 128 - bits = 64 - (bits - 64) by omega]
    have hd : 2 ^ 64 = 2 ^ (bits - 64) * 2 ^ (64 - (bits - 64)) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hsplit : ∀ a b, (a * 2 ^ 64 + b) / 2 ^ (64 - (bits - 64)) =
        a * 2 ^ (bits - 64) + b / 2 ^ (64 - (bits - 64)) := fun a b => by
      rw [hd, ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ (bits - 64)) _,
        Nat.mul_add_div (Nat.two_pow_pos _)]
    constructor
    · rintro ⟨rfl, hlo_eq⟩
      rw [hsplit, hsplit, hlo_eq]
    · intro h
      rw [hsplit, hsplit] at h
      have hlt_b : klo / 2 ^ (64 - (bits - 64)) < 2 ^ (bits - 64) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hd]
        exact hklo
      have hlt_d : lo / 2 ^ (64 - (bits - 64)) < 2 ^ (bits - 64) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hd]
        exact hlo
      have hkhi_eq := hi_eq_of_div_split hlt_b hlt_d h
      subst hkhi_eq
      refine ⟨rfl, by omega⟩

-- The mask of a prefix of `bits` bits, at most 64, in a word whose top bit is the prefix's first.
set_option mp.autoProve false in
mp def prefixMask (bits : UInt64) requires bits ≤ 64
    ensures result = if bits = 0 then 0 else 2 ^ 64 - 2 ^ (64 - bits) : UInt64 :=
  if bits == 0 then 0 else 0xFFFFFFFFFFFFFFFF <<< (64 - bits)

mp prove prefixMask by
  mp_vcgen
  all_goals
    (try simp only [prefixMask.Pre, prefixMask.Post, UInt64.reduceToNat, Scalar.toNat_u64,
      beq_iff_eq] at *)
  all_goals first
    | done
    | exact True.intro
    | omega
    | (simp [‹bits = 0›])
    | {
        have hne : bits.toNat ≠ 0 := fun h => ‹¬ bits = 0› (UInt64.toNat_inj.mp (by simp [h]))
        have h64 : ((64 : UInt64) - bits).toNat = 64 - bits.toNat := by
          rw [UInt64.toNat_sub]
          simp
          omega
        first
        | omega
        | {
            simp only [hne, ↓reduceIte, UInt64.toNat_shiftLeft, UInt64.reduceToNat, h64,
              Nat.mod_eq_of_lt (show 64 - bits.toNat < 64 by omega), Nat.shiftLeft_eq]
            have hpow : 2 ^ (64 - bits.toNat) ≤ 2 ^ 64 :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h1 : (2 ^ 64 - 1) * 2 ^ (64 - bits.toNat) =
                (2 ^ (64 - bits.toNat) - 1) * 2 ^ 64 + (2 ^ 64 - 2 ^ (64 - bits.toNat)) := by
              have _h1_le : 1 ≤ 2 ^ (64 - bits.toNat) := Nat.one_le_two_pow
              have _h64_le : 1 ≤ 2 ^ 64 := by decide
              rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm (2 ^ 64) _]
              omega
            rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          }
      }

-- Add the network of the first `bits` bits of the address `hi`, `lo` for the peer in slot `peer`:
-- false when the table is full or the prefix is longer than the address.
set_option mp.autoProve false in
public mp def addRoute (t : &mut Routes) (v6 : Bool) (hi : UInt64) (lo : UInt64) (bits : UInt64)
    (peer : UInt64)
    ensures (result = true ↔ t.count < 64 ∧
        (v6 = true ∧ bits ≤ 128 ∨ v6 = false ∧ bits ≤ 32)) ∧
      (result = false → t' = t) ∧
      (result = true → ∃ r : Route, t'.toList = t.toList ++ [r] ∧
        r.v6 = v6 ∧ r.bits = bits ∧ r.peer = peer ∧
        (v6 = false → r.hi = 0 ∧ r.mhi = 0 ∧
          ∀ (k : Key), k.v6 = false →
            (r.Matches k ↔ prefixMatches 32 lo k.lo.toNat bits)) ∧
        (v6 = true →
          ∀ (k : Key), k.v6 = true →
            (r.Matches k ↔ prefixMatches 128 (hi * 2 ^ 64 + lo)
              (k.hi.toNat * 2 ^ 64 + k.lo.toNat) bits))) :
    Bool := do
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

private theorem routes_toList_append (t t' : Routes) (hc : t.count.toNat < 64)
    (hcount : t'.count.toNat = t.count.toNat + 1)
    (hold : ∀ j (hj : j < t.count.toNat), t'.entry ⟨j, by omega⟩ = t.entry ⟨j, by omega⟩) :
    t'.toList = t.toList ++ [t'.entry ⟨t.count.toNat, hc⟩] := by
  have hlen : t.toList.length = t.count.toNat := by
    simp [Routes.toList, Nat.min_comm]
    omega
  have hlen' : t'.toList.length = t.count.toNat + 1 := by
    simp [Routes.toList, Nat.min_comm, hcount]
    omega
  apply List.ext_getElem
  · simp [hlen, hlen']
  · intro j hj1 hj2
    have hget' : t'.toList[j] = t'.entry ⟨j, by omega⟩ := by
      simp only [Routes.toList, List.getElem_take, List.getElem_ofFn]
    rw [hget']
    by_cases hlt : j < t.count.toNat
    · have hlt' : j < t.toList.length := by omega
      rw [List.getElem_append_left hlt']
      have hget : t.toList[j] = t.entry ⟨j, by omega⟩ := by
        simp only [Routes.toList, List.getElem_take, List.getElem_ofFn]
      rw [hget]
      exact hold j hlt
    · have hj_eq : j = t.count.toNat := by omega
      subst hj_eq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- Proves the IPv6 matching equivalence for a newly inserted route in `addRoute`. Proved by
`cidr6_matches_iff` and modular arithmetic on `bits - 64`. -/
private theorem addRoute_v6_matches {hi lo khi klo bits mhi mlo : UInt64} (hbits : bits.toNat ≤ 128)
    (hm :
      (bits.toNat < 64 ∧
          mhi.toNat = (if bits.toNat = 0 then 0 else 2 ^ 64 - 2 ^ (64 - bits.toNat)) ∧
          mlo = 0) ∨
        (64 ≤ bits.toNat ∧ mhi = 18446744073709551615 ∧
          mlo.toNat =
            (if (18446744073709551552 + bits.toNat) % 18446744073709551616 = 0 then 0
            else
              2 ^ 64 - 2 ^ (64 - (18446744073709551552 + bits.toNat) % 18446744073709551616)))) :
    (khi &&& mhi = hi &&& mhi ∧ klo &&& mlo = lo &&& mlo) ↔
      prefixMatches 128 (hi.toNat * 2 ^ 64 + lo.toNat) (khi.toNat * 2 ^ 64 + klo.toNat)
        bits.toNat := by
  simp only [← UInt64.toNat_inj, UInt64.toNat_and]
  have hc64 := cidr6_matches_iff hi.toNat lo.toNat khi.toNat klo.toNat bits.toNat
    ⟨hi.toNat_lt, lo.toNat_lt, khi.toNat_lt, klo.toNat_lt, hbits⟩
  by_cases hlt64 : bits.toNat < 64
  · rcases hm with ⟨_, hmhi, hmlo⟩ | ⟨hge, _, _⟩
    · simp only [hlt64, ↓reduceIte] at hc64
      simp_all
    · omega
  · rcases hm with ⟨hlt, _, _⟩ | ⟨_, hmhi, hmlo⟩
    · omega
    · simp only [hlt64, ↓reduceIte] at hc64
      have h64 : (18446744073709551552 + bits.toNat) % 18446744073709551616 =
          bits.toNat - 64 := by
        rw [show 18446744073709551552 + bits.toNat =
            18446744073709551616 + (bits.toNat - 64) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp_all

mp prove addRoute by
  mp_vcgen
  all_goals
    try
      simp only [addRoute.Pre, addRoute.Post, prefixMask.Pre, prefixMask.Post, Bool.false_eq_true,
        Bool.true_eq_false, Bool.not_eq_true', UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
        UInt64.toNat_sub, UInt64.reduceToNat, Scalar.toNat_u64, Scalar.bound_u64, decide_eq_true_eq,
        sizeMax] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try exact ⟨⟨False.elim, fun ⟨_, _⟩ => by grind⟩, fun _ => by simp, False.elim⟩
  all_goals
    try (
      cases v6 <;> simp_all
      done)
  all_goals
    have hc : t.count.toNat < 64 := by omega
    have hcount : (t.count + 1).toNat = t.count.toNat + 1 := by
      simp [UInt64.toNat_add]
      omega
    refine ⟨⟨fun _ => ⟨hc, ?_⟩, fun _ => by simp⟩, False.elim, fun _ => ?_⟩
    · try (
        left
        grind)
      try (
        right
        grind)
    · refine ⟨_, routes_toList_append _ _ hc hcount fun j hj => ?_, ?_, ?_, ?_, ?_⟩
      · have hne : t.count.toNat ≠ j := by omega
        simp only [Routes.entry, Fin.getElem_fin, Vector.getElem_set, hne, ↓reduceIte]
      · simp [Routes.entry, Vector.getElem_set_self]
      · simp [Routes.entry, Vector.getElem_set_self]
      · simp [Routes.entry, Vector.getElem_set_self]
      · constructor
        · intro hv6
          try (
            exfalso
            simp_all
            done)
          try
            refine ⟨by simp_all [Routes.entry, Vector.getElem_set_self],
              by simp_all [Routes.entry, Vector.getElem_set_self], fun k hkv6 => ?_⟩
            simp only [Route.Matches, Routes.entry, Fin.getElem_fin, Vector.getElem_set_self,
              hv6, hkv6, true_and, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
              Nat.shiftRight_eq_div_pow]
            have hdiv := topMask64_div_32 bits.toNat (by omega)
            simp_all [and_topMask_eq_iff 32 lo.toNat k.lo.toNat bits.toNat (by omega)]
        · intro hv6 k hkv6
          try (
            exfalso
            simp_all
            done)
          try
            simp only [Route.Matches, Routes.entry, Fin.getElem_fin, Vector.getElem_set_self,
              hv6, hkv6, true_and]
            exact addRoute_v6_matches (by omega)
              (by try exact Or.inl ⟨by omega, by assumption, rfl⟩
                  try exact Or.inr ⟨by omega, rfl, by assumption⟩)

/-! ## Looking an address up -/

/-- Witness that index `i` is the best matching route found among the first `n` entries of `t`.
This is proof-only evidence. -/
public structure ScannedHit (t : Routes) (k : Key) (n : Nat) (best bestBits : UInt64)
    (i : Nat) : Prop where
  /-- `i` is in bounds of `t.toList` -/
  inBounds : i < t.toList.length
  /-- `i` lies before the scan frontier `n` -/
  beforeN : i < n
  /-- the route at `i` matches `k` -/
  matchesKey : t.toList[i].Matches k
  /-- every matching route before `n` has prefix length at most `t.toList[i].bits` -/
  maximal : ∀ j (hj : j < t.toList.length), j < n → t.toList[j].Matches k →
    t.toList[j].bits ≤ t.toList[i].bits
  /-- every earlier matching route has strictly shorter prefix length -/
  earliest : ∀ j (hj : j < i), t.toList[j].Matches k → t.toList[j].bits < t.toList[i].bits
  /-- `best` holds the peer of route `i` -/
  peerEq : best.toNat = t.toList[i].peer
  /-- `bestBits` holds the prefix length of route `i` -/
  bitsEq : bestBits.toNat = t.toList[i].bits

/-- What the scan of the first `n` entries has found: no route among them holds `k` and the peer
is `noPeer`, or `best` and `bestBits` record a `ScannedHit` before `n`. This is the loop invariant
of `lookup`, over the table's model. -/
@[expose] public def Scanned (t : Routes) (k : Key) (n : Nat) (found : Bool)
    (best bestBits : UInt64) : Prop :=
  (found = false → best.toNat = noPeer ∧
    ∀ j (hj : j < t.toList.length), j < n → ¬ t.toList[j].Matches k) ∧
  (found = true → ∃ i, ScannedHit t k n best bestBits i)

/-- Current lookup scan state passed to `scanned_take` and `scanned_skip`. This is proof-only
data. -/
private structure ScanState where
  /-- the route table being scanned -/
  routes : Routes
  /-- the address key being looked up -/
  key : Key
  /-- the number of entries scanned so far -/
  idx : Nat
  /-- whether any matching entry has been found -/
  found : Bool
  /-- the peer slot of the best matching entry so far -/
  best : UInt64
  /-- the prefix length of the best matching entry so far -/
  bestBits : UInt64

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

/-- Evidence that the route at `st.idx` is active, matches `st.key`, and improves the best prefix
found so far. This is proof-only evidence. -/
private structure TakeRouteStep (st : ScanState) (hn : st.idx < 64) : Prop where
  /-- the entry index is below the active route count -/
  inUse : st.idx < st.routes.count.toNat
  /-- the entry matches the lookup key -/
  matchesKey : (st.routes.entry ⟨st.idx, hn⟩).Matches st.key
  /-- either no route was found yet or this entry has a strictly longer prefix -/
  longer : st.found = false ∨ st.bestBits.toNat < (st.routes.entry ⟨st.idx, hn⟩).bits

/-- An entry in use that holds `k` with a longer prefix than the best so far, or the first that
holds it, becomes the best. Proved by splitting on `st.found` and comparing prefix lengths. -/
private theorem scanned_take (st : ScanState) (hn : st.idx < 64)
    (inv : Scanned st.routes st.key st.idx st.found st.best st.bestBits)
    (hstep : TakeRouteStep st hn) :
    Scanned st.routes st.key (st.idx + 1) true st.routes.peer[st.idx] st.routes.bits[st.idx] := by
  have inUse := hstep.inUse
  have holds := hstep.matchesKey
  have longer := hstep.longer
  have hlen : st.idx < st.routes.toList.length := by
    simp
    omega
  refine ⟨fun h => absurd h (by simp), fun _ => ⟨st.idx, ?_⟩⟩
  refine ⟨hlen, by omega, by simpa using holds, ?_, ?_, by simp [Routes.entry], by simp [Routes.entry]⟩
  · intro j hj hjn hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · cases hfound : st.found with
      | false =>
        rw [hfound] at inv
        exact absurd hm (inv.1 rfl |>.2 j hj hjn)
      | true =>
        rw [hfound] at inv longer
        obtain ⟨i, hit⟩ := inv.2 rfl
        have hall := hit.maximal j hj hjn hm
        have hbits := hit.bitsEq
        have hlt := longer.resolve_left (by simp)
        simp only [Routes.getElem_toList, Routes.entry] at hall hbits hlt ⊢
        omega
    · exact Nat.le_refl _
  · intro j hjn hm
    have hj : j < st.routes.toList.length := by omega
    cases hfound : st.found with
    | false =>
      rw [hfound] at inv
      exact absurd hm (inv.1 rfl |>.2 j hj hjn)
    | true =>
      rw [hfound] at inv longer
      obtain ⟨i, hit⟩ := inv.2 rfl
      have hall := hit.maximal j hj (by omega) hm
      have hbits := hit.bitsEq
      have hlt := longer.resolve_left (by simp)
      simp only [Routes.getElem_toList, Routes.entry] at hall hbits hlt ⊢
      omega

/-- An entry that is not in use, does not hold `k`, or holds it with a prefix no longer than the
best so far's leaves the best as it was. -/
private theorem scanned_skip (st : ScanState) (hn : st.idx < 64)
    (inv : Scanned st.routes st.key st.idx st.found st.best st.bestBits)
    (skip : st.idx < st.routes.count.toNat → (st.routes.entry ⟨st.idx, hn⟩).Matches st.key →
      st.found = true ∧ (st.routes.entry ⟨st.idx, hn⟩).bits ≤ st.bestBits.toNat) :
    Scanned st.routes st.key (st.idx + 1) st.found st.best st.bestBits := by
  refine ⟨fun h => ⟨(inv.1 h).1, fun j hj hjn hm => ?_⟩, fun h => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · exact (inv.1 h).2 j hj hjn hm
    · have huse : st.idx < st.routes.count.toNat := by
        simp at hj
        omega
      have hs := skip huse (by simpa using hm)
      simp [h] at hs
  · obtain ⟨i, hit⟩ := inv.2 h
    refine ⟨i, hit.inBounds, Nat.lt_succ_of_lt hit.beforeN, hit.matchesKey, fun j hj hjn hmj => ?_,
      hit.earliest, hit.peerEq, hit.bitsEq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · exact hit.maximal j hj hjn hmj
    · have huse : st.idx < st.routes.count.toNat := by
        simp at hj
        omega
      have hle := (skip huse (by simpa using hmj)).2
      have hbits := hit.bitsEq
      simp only [Routes.getElem_toList, Routes.entry] at hle hbits ⊢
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
    have hj64 : j < 64 := by
      simp at hj
      omega
    exact (inv.1 rfl).2 j hj hj64 hm
  | true =>
    obtain ⟨i, hit⟩ := inv.2 rfl
    refine Or.inr ⟨i, hit.inBounds, ⟨hit.inBounds, hit.matchesKey, fun j hj => ?_, hit.earliest⟩,
      hit.peerEq⟩
    have hj64 : j < 64 := by
      simp at hj
      omega
    exact hit.maximal j hj hj64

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
    refine scanned_take ⟨t, k, pref.length, found', best', bestBits'⟩ (by
      dsimp only
      omega) hinv ⟨?_, ?_, ?_⟩
    · dsimp only
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat'] at h_then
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
    all_goals try (
      exfalso
      simp only [not_true_eq_false, Bool.false_eq_true] at *
      done)
    all_goals try (
      exfalso
      omega)
    all_goals
      refine scanned_skip ⟨t, k, pref.length, found', best', bestBits'⟩ (by
        dsimp only
        omega) hinv fun inUse holds => ?_
      simp only [Route.Matches, Routes.entry, Fin.getElem_fin] at holds ⊢
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', beq_iff_eq,
        Bool.not_eq_true', Bool.not_eq_false] at *
    all_goals try omega
    all_goals try exact ⟨by assumption, by omega⟩
    all_goals try simp_all
  mp_case loop_exit =>
    simp only [lookup.Post, length_range_usize] at *
    exact lookup_of_scanned hinv
  all_goals
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [sizeMax] at *
    omega

/-! ## The addresses of a packet -/

/-- The big-endian 32-bit value at byte offset `pos` of `pkt`. -/
@[expose] public def be32Spec (pkt : List UInt8) (pos : Nat) : Nat :=
  (pkt.getD pos 0).toNat * 2 ^ 24 + (pkt.getD (pos + 1) 0).toNat * 2 ^ 16 +
    (pkt.getD (pos + 2) 0).toNat * 2 ^ 8 + (pkt.getD (pos + 3) 0).toNat

/-- The big-endian 64-bit value at byte offset `pos` of `pkt`. -/
@[expose] public def be64Spec (pkt : List UInt8) (pos : Nat) : Nat :=
  be32Spec pkt pos * 2 ^ 32 + be32Spec pkt (pos + 4)

/-- The expected `Key` for an IPv4/IPv6 packet of length `len` at the given header offsets
(`v4off = 16, v6off = 24` for RFC 791/8200 destination; `v4off = 12, v6off = 8` for source). -/
@[expose] public def addrKeySpec (v4off v6off : Nat) (pkt : List UInt8) (len : Nat) : Option Key :=
  if 20 ≤ len ∧ (pkt.getD 0 0).toNat / 16 = 4 then
    some ⟨false, 0, UInt64.ofNat (be32Spec pkt v4off)⟩
  else if 40 ≤ len ∧ (pkt.getD 0 0).toNat / 16 = 6 then
    some ⟨true, UInt64.ofNat (be64Spec pkt v6off), UInt64.ofNat (be64Spec pkt (v6off + 8))⟩
  else none

/-- Taking the first `len` bytes of a packet preserves `addrKeySpec` when offsets fit in `len`. -/
public theorem addrKeySpec_take {v4off v6off len : Nat} {pkt : List UInt8}
    (hv4 : v4off + 4 ≤ 20) (hv6 : v6off + 16 ≤ 40) :
    addrKeySpec v4off v6off (pkt.take len) len = addrKeySpec v4off v6off pkt len := by
  have hget : ∀ k, k < len → (pkt.take len).getD k 0 = pkt.getD k 0 := by
    intro k hk
    simp [List.getD_eq_getElem?_getD, hk]
  have hbe32 : ∀ pos, pos + 4 ≤ len → be32Spec (pkt.take len) pos = be32Spec pkt pos := by
    intro pos hp
    simp only [be32Spec]
    rw [hget pos (by omega), hget (pos + 1) (by omega),
      hget (pos + 2) (by omega), hget (pos + 3) (by omega)]
  have hbe64 : ∀ pos, pos + 8 ≤ len → be64Spec (pkt.take len) pos = be64Spec pkt pos := by
    intro pos hp
    simp only [be64Spec]
    rw [hbe32 pos (by omega), hbe32 (pos + 4) (by omega)]
  simp only [addrKeySpec]
  by_cases h20 : 20 ≤ len
  · rw [hget 0 (by omega)]
    by_cases h4 : (pkt.getD 0 0).toNat / 16 = 4
    · simp only [h20, h4, and_self, ↓reduceIte, hbe32 v4off (by omega)]
    · by_cases h40 : 40 ≤ len
      · simp only [h20, h4, and_false, ↓reduceIte, h40, true_and]
        by_cases h6 : (pkt.getD 0 0).toNat / 16 = 6
        · simp only [h6, ↓reduceIte, hbe64 v6off (by omega), hbe64 (v6off + 8) (by omega)]
        · simp only [h6, ↓reduceIte]
      · simp only [h20, h4, and_false, ↓reduceIte, h40, false_and]
  · have h40 : ¬ (40 ≤ len) := by omega
    simp only [h20, false_and, ↓reduceIte, h40]

private theorem or_shift_mul (k s a b : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ (k + s)) ||| (b * 2 ^ s) = (a * 2 ^ k + b) * 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm (a * 2 ^ k) (2 ^ s), Nat.mul_comm b (2 ^ s),
    Nat.mul_comm (a * 2 ^ k + b) (2 ^ s),
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  by_cases his : s ≤ i
  · simp only [his, decide_true, Bool.true_and]
    rw [Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add _ hb]
    by_cases hik : i - s < k
    · have h0 : (2 ^ k * a).testBit (i - s) = false := by
        rw [Nat.testBit_two_pow_mul]
        simp [show ¬(k ≤ i - s) by omega]
      simp [hik, h0]
    · have hbi : b.testBit (i - s) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
      have h0 : (2 ^ k * a).testBit (i - s) = a.testBit (i - s - k) := by
        rw [Nat.testBit_two_pow_mul]
        simp [show k ≤ i - s by omega]
      simp [hik, hbi, h0]
  · simp [his]

private theorem be32_bitwise (a b c d : UInt8) :
    ((a.toUInt64 <<< 24) ||| (b.toUInt64 <<< 16) ||| (c.toUInt64 <<< 8) ||| d.toUInt64).toNat =
      a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    Nat.shiftLeft_eq, UInt64.reduceToNat,
    Nat.mod_eq_of_lt (show a.toNat * 2 ^ 24 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat * 2 ^ 16 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c.toNat * 2 ^ 8 < 2 ^ 64 by omega)]
  rw [or_shift_mul 8 16 a.toNat b.toNat hb, or_shift_mul 8 8 _ c.toNat hc]
  have h0 := or_shift_mul 8 0 ((a.toNat * 2 ^ 8 + b.toNat) * 2 ^ 8 + c.toNat) d.toNat hd
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at h0
  rw [h0]
  omega

private theorem be32Spec_lt (pkt : List UInt8) (pos : Nat) : be32Spec pkt pos < 2 ^ 32 := by
  simp only [be32Spec]
  have h0 := (pkt.getD pos 0).toNat_lt
  have h1 := (pkt.getD (pos + 1) 0).toNat_lt
  have h2 := (pkt.getD (pos + 2) 0).toNat_lt
  have h3 := (pkt.getD (pos + 3) 0).toNat_lt
  omega

-- The big-endian number of the four bytes at `pos` of `pkt`.
set_option mp.autoProve false in
mp def be32At (pkt : &Arr UInt8 2048) (pos : usize) requires pos + 4 ≤ 2048
    ensures result = be32Spec pkt.toList pos : UInt64 :=
  (pkt[pos].toUInt64 <<< 24) ||| (pkt[pos + 1].toUInt64 <<< 16) |||
    (pkt[pos + 2].toUInt64 <<< 8) ||| pkt[pos + 3].toUInt64

mp prove be32At by
  mp_vcgen
  all_goals
    (try simp only [be32At.Pre, be32At.Post, be32Spec, UInt64.reduceToNat, Scalar.toNat_u64,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
  · have hget : ∀ (k : Nat) (hk : k < 2048), pkt.toList.getD k 0 = pkt[k] := fun k hk => by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hget pos (by omega), hget (pos + 1) (by omega),
      hget (pos + 2) (by omega), hget (pos + 3) (by omega)]
    apply be32_bitwise
  all_goals first | done | exact True.intro | omega

-- The big-endian number of the eight bytes at `pos` of `pkt`.
set_option mp.autoProve false in
mp def be64At (pkt : &Arr UInt8 2048) (pos : usize) requires pos + 8 ≤ 2048
    ensures result = be64Spec pkt.toList pos : UInt64 :=
  (be32At (&pkt) pos <<< 32) ||| be32At (&pkt) (pos + 4)

mp prove be64At by
  mp_vcgen
  all_goals
    (try simp only [be64At.Pre, be64At.Post, be32At.Pre, be32At.Post, be64Spec,
      UInt64.reduceToNat, Scalar.toNat_u64, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
  all_goals first
    | done
    | exact True.intro
    | omega
    | {
        have hlt1 := be32Spec_lt pkt.toList pos
        have hlt2 := be32Spec_lt pkt.toList (pos + 4)
        simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.reduceToNat, Nat.shiftLeft_eq]
        simp_all only [Nat.mod_eq_of_lt (show be32Spec pkt.toList pos * 2 ^ 32 < 2 ^ 64 by omega)]
        have h0 := or_shift_mul 32 0 (be32Spec pkt.toList pos)
          (be32Spec pkt.toList (pos + 4)) hlt2
        simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at h0
        exact h0
      }

-- The address at `pos` of `pkt` into `k`: sixteen bytes when `v6` holds and four otherwise.
set_option mp.autoProve false in
mp def addrAt (pkt : &Arr UInt8 2048) (pos : usize) (v6 : Bool) (k : &mut Key)
    requires pos + 16 ≤ 2048
    ensures k'.v6 = v6 ∧
      k'.hi.toNat = (if v6 then be64Spec pkt.toList pos else 0) ∧
      k'.lo.toNat = (if v6 then be64Spec pkt.toList (pos + 8) else be32Spec pkt.toList pos) :
    Unit := do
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
    (try simp only [addrAt.Pre, addrAt.Post, be64At.Pre, be64At.Post, be32At.Pre, be32At.Post,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega | simp_all

-- Whether the packet of `len` bytes in `pkt` is an IPv4 packet: its version is 4 and it holds a
-- header of 20 bytes.
set_option mp.autoProve false in
mp def isV4 (pkt : &Arr UInt8 2048) (len : usize)
    ensures result = true ↔ 20 ≤ len ∧ pkt[0].toNat / 16 = 4 : Bool :=
  len ≥ 20 && pkt[0] ≥ 64 && pkt[0] < 80

mp prove isV4 by
  mp_vcgen
  all_goals
    try
      simp only [isV4.Pre, isV4.Post, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
        UInt8.reduceToNat, Bool.false_eq_true, decide_eq_true_eq] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
      rw [false_iff]
      rintro ⟨_, _⟩
      omega)
  all_goals
    simp only [true_iff]
    exact ⟨by omega, by omega⟩

-- Whether the packet of `len` bytes in `pkt` is an IPv6 packet: its version is 6 and it holds a
-- header of 40 bytes.
set_option mp.autoProve false in
mp def isV6 (pkt : &Arr UInt8 2048) (len : usize)
    ensures result = true ↔ 40 ≤ len ∧ pkt[0].toNat / 16 = 6 : Bool :=
  len ≥ 40 && pkt[0] ≥ 96 && pkt[0] < 112

mp prove isV6 by
  mp_vcgen
  all_goals
    try
      simp only [isV6.Pre, isV6.Post, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
        UInt8.reduceToNat, Bool.false_eq_true, decide_eq_true_eq] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
      rw [false_iff]
      rintro ⟨_, _⟩
      omega)
  all_goals
    simp only [true_iff]
    exact ⟨by omega, by omega⟩

-- The destination address of the packet of `len` bytes in `pkt` into `k`: false, with `k` as it
-- was, when the packet is neither an IPv4 nor an IPv6 packet.
set_option mp.autoProve false in
public mp def dstKey (pkt : &Arr UInt8 2048) (len : usize) (k : &mut Key)
    ensures (result = true ↔ (addrKeySpec 16 24 pkt.toList len).isSome) ∧
      (result = true → addrKeySpec 16 24 pkt.toList len = some k') ∧
      (result = false → k' = k) : Bool := do
  if isV4 (&pkt) len then
    addrAt (&pkt) 16 false (&mut k)
    return true
  if isV6 (&pkt) len then
    addrAt (&pkt) 24 true (&mut k)
    return true
  return false

private theorem be64Spec_lt (pkt : List UInt8) (pos : Nat) : be64Spec pkt pos < 2 ^ 64 := by
  have h1 := be32Spec_lt pkt pos
  have h2 := be32Spec_lt pkt (pos + 4)
  simp only [be64Spec]
  omega

mp prove dstKey by
  mp_vcgen
  all_goals
    (try simp only [dstKey.Pre, dstKey.Post, isV4.Pre, isV4.Post, isV6.Pre, isV6.Post,
      addrAt.Pre, addrAt.Post, addrKeySpec] at *)
    first | done | exact True.intro | omega |
      {
        have hp0 : (pkt.toList.getD 0 0).toNat = pkt[0].toNat := by simp [List.getD_eq_getElem?_getD]
        have h32 := be32Spec_lt pkt.toList 16
        have h64a := be64Spec_lt pkt.toList 24
        have h64b := be64Spec_lt pkt.toList 32
        try cases ‹Key›
        simp_all [← UInt64.toNat_inj, Nat.mod_eq_of_lt]
        all_goals try (split <;> simp_all)
        all_goals try omega
      }

-- The source address of the packet of `len` bytes in `pkt` into `k`: false, with `k` as it was,
-- when the packet is neither an IPv4 nor an IPv6 packet.
set_option mp.autoProve false in
public mp def srcKey (pkt : &Arr UInt8 2048) (len : usize) (k : &mut Key)
    ensures (result = true ↔ (addrKeySpec 12 8 pkt.toList len).isSome) ∧
      (result = true → addrKeySpec 12 8 pkt.toList len = some k') ∧
      (result = false → k' = k) : Bool := do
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
    (try simp only [srcKey.Pre, srcKey.Post, isV4.Pre, isV4.Post, isV6.Pre, isV6.Post,
      addrAt.Pre, addrAt.Post, addrKeySpec] at *)
    first | done | exact True.intro | omega |
      {
        have hp0 : (pkt.toList.getD 0 0).toNat = pkt[0].toNat := by simp [List.getD_eq_getElem?_getD]
        have h32 := be32Spec_lt pkt.toList 12
        have h64a := be64Spec_lt pkt.toList 8
        have h64b := be64Spec_lt pkt.toList 16
        try cases ‹Key›
        simp_all [← UInt64.toNat_inj, Nat.mod_eq_of_lt]
        all_goals try (split <;> simp_all)
        all_goals try omega
      }

end Millipede.Examples.Wg

mp unit
