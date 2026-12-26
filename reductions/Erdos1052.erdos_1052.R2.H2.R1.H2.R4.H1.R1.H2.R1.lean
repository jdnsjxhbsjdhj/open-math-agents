import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1

/-
# Excluding smooth odd binary exponents from the stripped growth condition

For odd exponents of the stripped equations, H1 requires a prime divisor above
127. This excludes the infinite set of odd 127-smooth exponents. H2 asks for
the parent's support growth estimate on even exponents and on odd exponents
with such a prime divisor. The proof applies H1 to the original witness.

The preservation of the stripped set and outer identity is due to @lettucrisp
and the authors credited in the R4 parent. The support-growth reduction builds
on the bounded support estimates of swarm session 2b25. The prime-factor
obstruction and this reduction were developed by session sess-20261209-0315-6070.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1_H2_R1

/-- Any admissible odd exponent has a prime divisor above 127. The statement
keeps the inner and outer stripped equations, without a cardinality cutoff. -/
def H1 : Prop :=
  ∀ {a q k k₀ j : ℕ}, ∀ T S : Finset ℕ,
    q.Prime → q ≠ 2 → 2 ≤ k → Odd a →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p →
    (5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1) →
    (1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) →
    ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a

/-- The original growth condition restricted to the surviving exponents. -/
def H2 : Prop :=
  ∀ q k k₀ j : ℕ, ∀ T : Finset ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ≠ 9 →
    q ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (ordCompl[2] (1 + q ^ k)).primeFactors.erase q ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase q ⊆ T) →
    2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    q ^ j * ((1 + q ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * q ^ k * ∏ p ∈ T, p →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ j)
          (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ j)
           else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ j then
             ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
               ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - 2)
           else ∏ t ∈ Finset.Icc 1 j, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
    let admissible (a : ℕ) (S' : Finset ℕ) : Prop :=
      1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p
    ∃ C : ℕ, ∀ a : ℕ,
      (5 ≤ a ∧ k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1)) →
      (Even a ∨ ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a) →
      (∃ S' : Finset ℕ, admissible a S') →
      ∃ S' : Finset ℕ, admissible a S' ∧ (S'.card + 1) * 2 ^ S'.card ≤ C * (a + 1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1.H2 := by
  intro factor shrink q k k₀ j T prime q2 hk core closed nonempty members
    initial closure hk₀ hj gap identity ceiling
  obtain ⟨C, small⟩ := shrink q k k₀ j T prime q2 hk core closed nonempty
    members initial closure hk₀ hj gap identity ceiling
  refine ⟨C, ?_⟩
  intro a eligible witnesses
  have cases : Even a ∨ ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a := by
    rcases Nat.even_or_odd a with even | odd
    · exact Or.inl even
    · obtain ⟨S, good⟩ := witnesses
      exact Or.inr (factor T S prime q2 hk odd members identity eligible good)
  exact small a eligible cases witnesses

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1_H2_R1
