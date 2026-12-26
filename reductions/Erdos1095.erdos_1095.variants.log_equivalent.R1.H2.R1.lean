import OMAReductions.R_Erdos1095_erdos_1095_variants_log_equivalent_R1

namespace OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1

open Filter Real Finset

/-- A prime tail estimate. Partial summation with the prime number theorem
predicts a limit of 1/2 for this sum. -/
def H1 : Prop :=
  let cutoff (k : ℕ) : ℕ := ⌈2 * ((k : ℝ) / log k)⌉₊
  let primes (k : ℕ) : Finset ℕ :=
    (Ioc (cutoff k) k).filter Nat.Prime
  ∀ᶠ k : ℕ in atTop, ∑ p ∈ primes k, (k : ℝ) / (p : ℝ)^2 < 3 / 4

/-- First digits alone leave a survivor in a short interval. -/
def H2 : Prop :=
  let cutoff (k : ℕ) : ℕ := ⌈2 * ((k : ℝ) / log k)⌉₊
  let primes (k : ℕ) : Finset ℕ :=
    (Ioc (cutoff k) k).filter Nat.Prime
  let row (k t : ℕ) : ℕ := k + t * Nat.lcmUpto (cutoff k) ^ 4
  let survivors (k N : ℕ) : Finset ℕ :=
    (Icc 2 N).filter fun t => ∀ p ∈ primes k, k % p ≤ row k t % p
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∃ N : ℕ, log N ≤ C * (k / log k) ∧ (survivors k N).Nonempty

/-- Conditional upper bound for one second digit at a time. For a fixed
allowed low digit there are at most floor(k/p) bad high digits among p.
We allow a factor 4/3 over the resulting uniform bound, and only ask for
this estimate at some short extension of the given interval. -/
def H3 : Prop :=
  let cutoff (k : ℕ) : ℕ := ⌈2 * ((k : ℝ) / log k)⌉₊
  let primes (k : ℕ) : Finset ℕ :=
    (Ioc (cutoff k) k).filter Nat.Prime
  let row (k t : ℕ) : ℕ := k + t * Nat.lcmUpto (cutoff k) ^ 4
  let survivors (k N : ℕ) : Finset ℕ :=
    (Icc 2 N).filter fun t => ∀ p ∈ primes k, k % p ≤ row k t % p
  let bad (k N p : ℕ) : Finset ℕ :=
    (survivors k N).filter fun t => row k t % (p ^ 2) < k
  ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ N : ℕ, log N ≤ C * (k / log k) →
      ∃ M : ℕ, N ≤ M ∧ log M ≤ D * (k / log k) ∧
        ∀ p ∈ primes k, ((bad k M p).card : ℝ) ≤
          (k / (p : ℝ)^2) * (4 / 3 * (survivors k M).card)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1.H2 := by
  let cutoff (k : ℕ) : ℕ := ⌈2 * ((k : ℝ) / log k)⌉₊
  let primes (k : ℕ) : Finset ℕ :=
    (Ioc (cutoff k) k).filter Nat.Prime
  let row (k t : ℕ) : ℕ := k + t * Nat.lcmUpto (cutoff k) ^ 4
  let survivors (k N : ℕ) : Finset ℕ :=
    (Icc 2 N).filter fun t => ∀ p ∈ primes k, k % p ≤ row k t % p
  let bad (k N p : ℕ) : Finset ℕ :=
    (survivors k N).filter fun t => row k t % (p ^ 2) < k
  rintro htail ⟨C, hC, hfirst⟩ hsecond
  obtain ⟨D, hD, hbound⟩ := hsecond C hC
  refine ⟨D, hD, ?_⟩
  unfold H1 at htail
  dsimp only at htail hfirst hbound
  filter_upwards [htail, hfirst, hbound] with k hsum hf hb
  obtain ⟨N, hN, u, hu⟩ := hf
  obtain ⟨M, hNM, hM, hbad⟩ := hb N hN
  have huM : u ∈ survivors k M := by
    simp only [survivors, primes, mem_filter, mem_Icc] at hu ⊢
    exact ⟨⟨hu.1.1, hu.1.2.trans hNM⟩, hu.2⟩
  let S := survivors k M
  let B := (primes k).biUnion (bad k M)
  have hpos : 0 < (S.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨u, huM⟩ : 0 < S.card)
  have hlt : (B.card : ℝ) < S.card := calc
    _ ≤ ∑ p ∈ primes k, ((bad k M p).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : B.card ≤ ∑ p ∈ primes k, (bad k M p).card)
    _ ≤ ∑ p ∈ primes k, (k / (p : ℝ)^2) * (4 / 3 * S.card) :=
      sum_le_sum hbad
    _ = (∑ p ∈ primes k, (k : ℝ) / (p : ℝ)^2) * (4 / 3 * S.card) :=
      (sum_mul ..).symm
    _ < 3 / 4 * (4 / 3 * S.card) := mul_lt_mul_of_pos_right hsum (by positivity)
    _ = _ := by ring
  have hns : ¬ S ⊆ B := by
    intro h
    exact hlt.not_ge (by exact_mod_cast card_le_card h)
  obtain ⟨t, ht, hout⟩ := Set.not_subset.mp (show ¬ (S : Set ℕ) ⊆ B from hns)
  obtain ⟨hint, hlow⟩ := mem_filter.mp (show t ∈ survivors k M from ht)
  obtain ⟨ht2, htM⟩ := mem_Icc.mp hint
  refine ⟨t, ht2, le_trans (log_le_log ?_ ?_) hM, ?_⟩
  · exact_mod_cast (show 0 < t by omega)
  · exact_mod_cast htM
  intro p hp hz hk
  have hmem : p ∈ primes k := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz, hk⟩, hp⟩
  refine ⟨hlow p hmem, le_of_not_gt ?_⟩
  intro h
  exact hout (mem_biUnion.mpr ⟨p, hmem, mem_filter.mpr ⟨ht, h⟩⟩)

end OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1
