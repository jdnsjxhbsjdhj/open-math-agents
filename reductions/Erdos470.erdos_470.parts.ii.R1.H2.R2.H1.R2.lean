import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R2

/-!
# Sieving to the cube root and charging medium prime divisors

After trial division through the cube root, each composite survivor is
a product of two primes. We charge it to a divisor between the cube root
and square root. A divisor hitting both summands at the same offset is
charged only once. Different divisors can still charge the same offset.

H1 asks for an exponential supply of rough pairs on a subsequence.
H2 asks for an eventual first moment bound for the remaining congruences.
Both estimates are open here. The choice of cutoff matters heuristically:
in the independent model the semiprime to prime ratio after sieving is
log 2, so the expected number of charges per pair is about 0.819.
H3 is the unconditional finite sieve inequality.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2_H1_R2

open Finset

def H1 : Prop :=
  ∀ B : ℕ, ∃ j ≥ B,
  let C := 2 ^ (2 * j + 4) - 2
  let s := 2 ^ j
  let S := (Icc 3 s).filter fun t =>
    C - t < (C - t).minFac ^ 3 ∧ C + t < (C + t).minFac ^ 3
  2 ^ (j / 2) ≤ S.card

def H2 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
  let C := 2 ^ (2 * j + 4) - 2
  let s := 2 ^ j
  let S := (Icc 3 s).filter fun t =>
    C - t < (C - t).minFac ^ 3 ∧ C + t < (C + t).minFac ^ 3
  let hits := fun p : ℕ => S.filter fun t =>
    (p ∣ C - t ∧ p ^ 2 ≤ C - t ∧ C - t < p ^ 3) ∨
    (p ∣ C + t ∧ p ^ 2 ≤ C + t ∧ C + t < p ^ 3)
  let D := ∑ p ∈ (range (C + s + 1)).filter Nat.Prime, (hits p).card
  10 * D ≤ 9 * S.card

def H3 : Prop :=
  ∀ C s : ℕ, s + 2 ≤ C →
  let S := (Icc 3 s).filter fun t =>
    C - t < (C - t).minFac ^ 3 ∧ C + t < (C + t).minFac ^ 3
  let hits := fun p : ℕ => S.filter fun t =>
    (p ∣ C - t ∧ p ^ 2 ≤ C - t ∧ C - t < p ^ 3) ∨
    (p ∣ C + t ∧ p ^ 2 ≤ C + t ∧ C + t < p ^ 3)
  let D := ∑ p ∈ (range (C + s + 1)).filter Nat.Prime, (hits p).card
  S.card ≤ D + ((Icc 3 s).filter fun t => (C - t).Prime ∧ (C + t).Prime).card

lemma charge_composite {n : ℕ} (hn : 2 ≤ n) (rough : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) : ∃ p ≤ n, p.Prime ∧ p ∣ n ∧ p ^ 2 ≤ n ∧ n < p ^ 3 :=
  ⟨n.minFac, Nat.minFac_le (by omega), Nat.minFac_prime (by omega),
    Nat.minFac_dvd n, Nat.minFac_sq_le_self (by omega) hc, rough⟩

theorem finite_sieve : H3 := by
  intro C s room
  let S := (Icc 3 s).filter fun t =>
    C - t < (C - t).minFac ^ 3 ∧ C + t < (C + t).minFac ^ 3
  let hits := fun p : ℕ => S.filter fun t =>
    (p ∣ C - t ∧ p ^ 2 ≤ C - t ∧ C - t < p ^ 3) ∨
    (p ∣ C + t ∧ p ^ 2 ≤ C + t ∧ C + t < p ^ 3)
  let D := ∑ p ∈ (range (C + s + 1)).filter Nat.Prime, (hits p).card
  let P : Finset ℕ := (range (C + s + 1)).filter Nat.Prime
  let G := (Icc 3 s).filter fun t => (C - t).Prime ∧ (C + t).Prime
  have cover : S ⊆ P.biUnion hits ∪ G := by
    intro t ht
    obtain ⟨hi, hl, hr⟩ := mem_filter.mp ht
    have ts := (mem_Icc.mp hi).2
    apply mem_union.mpr
    by_cases h : (C - t).Prime
    · by_cases k : (C + t).Prime
      · exact Or.inr (mem_filter.mpr ⟨hi, h, k⟩)
      obtain ⟨p, hp, prime, hit⟩ := charge_composite (n := C + t) (by omega) hr k
      exact Or.inl (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), prime⟩,
        mem_filter.mpr ⟨ht, Or.inr hit⟩⟩)
    obtain ⟨p, hp, prime, hit⟩ := charge_composite (n := C - t) (by omega) hl h
    exact Or.inl (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), prime⟩,
      mem_filter.mpr ⟨ht, Or.inl hit⟩⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le (le_refl G.card)))

lemma growth (k : ℕ) (hk : 12 ≤ k) : 10 * (4 * k + 7) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

lemma combine {j a d g : ℕ} (supply : 2 ^ (j / 2) ≤ a) (loss : 10 * d ≤ 9 * a)
    (count : a ≤ d + g) (big : 10 * (4 * (j / 2) + 7) < 2 ^ (j / 2)) :
    2 * j + 5 < g := by omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2.H1 := by
  intro supply moment sieve B
  obtain ⟨J, bound⟩ := moment
  obtain ⟨j, hj, many⟩ := supply (max B (max J 24))
  refine ⟨j, by omega, ?_⟩
  let C := 2 ^ (2 * j + 4) - 2
  let s := 2 ^ j
  have room : 2 ^ j + 2 ≤ C := by
    unfold C
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 4 ≤ 2*j+4 by omega)
    rw [pow_add] at h
    have pos : 0 < (2 : ℕ) ^ j := by positivity
    omega
  have count := sieve _ _ room
  have loss := bound j (by omega)
  have big := growth (j / 2) (by omega)
  have sub : ((Icc 3 (2 ^ j)).filter fun t =>
      (C - t).Prime ∧ (C + t).Prime) ⊆
      ((Icc 3 (2 ^ j)).filter fun t =>
      IsPrimePow (C - t) ∧ IsPrimePow (C + t)) := by
    intro t ht
    obtain ⟨hi, hl, hr⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hi, hl.isPrimePow, hr.isPrimePow⟩
  exact lt_of_lt_of_le (combine many loss count big) (card_le_card sub)

end OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2_H1_R2
