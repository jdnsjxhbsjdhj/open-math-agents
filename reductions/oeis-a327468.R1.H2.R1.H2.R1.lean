import OMAReductions.R_oeis_a327468_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a327468_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k B : ℕ, k ≤ 300 → 3 ≤ k → ∃ m : ℕ, 0 < m ∧
    (∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, B < p ∧ p < q) ∧
    ∀ r ∈ m.primeFactors, Odd r ∧
      r ∣ k ^ (m / r ^ m.factorization r) + (k - 1) ∧
      r ^ m.factorization r ∣ (k - 1) ^ (r - 1) - 1

def H2 : Prop :=
  ∀ k B : ℕ, 300 < k → 3 ≤ k → ∃ m : ℕ, 0 < m ∧
    (∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, B < p ∧ p < q) ∧
    ∀ r ∈ m.primeFactors, Odd r ∧
      r ∣ k ^ (m / r ^ m.factorization r) + (k - 1) ∧
      r ^ m.factorization r ∣ (k - 1) ^ (r - 1) - 1

theorem main : H1 → H2 → OMA.R_oeis_a327468_R1_H2_R1.H2 := by
  intro h1 h2 k B
  by_cases hle : k ≤ 300
  · exact h1 k B hle
  · exact h2 k B (by omega)

end OMA.R_oeis_a327468_R1_H2_R1_H2_R1
