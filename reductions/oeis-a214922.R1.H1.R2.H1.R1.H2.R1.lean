import OMAReductions.R_oeis_a214922_R1_H1_R2_H1_R1

/-!
Split tail 198 ≤ k at k = 498.
-/

namespace OMA.R_oeis_a214922_R1_H1_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 198 ≤ k → k ≤ 498 → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 1 ∧
      ∀ t : ℕ, (2 * t) ^ 3 ≤ m →
        ∃ p ∈ (m - (2 * t) ^ 3).primeFactors, p % 4 = 3 ∧
          ¬ Even (padicValNat p (m - (2 * t) ^ 3))) →
    S.card < k

def H2 : Prop :=
  ∀ k : ℕ, 498 < k → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 1 ∧
      ∀ t : ℕ, (2 * t) ^ 3 ≤ m →
        ∃ p ∈ (m - (2 * t) ^ 3).primeFactors, p % 4 = 3 ∧
          ¬ Even (padicValNat p (m - (2 * t) ^ 3))) →
    S.card < k

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 498
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a214922_R1_H1_R2_H1_R1_H2_R1
