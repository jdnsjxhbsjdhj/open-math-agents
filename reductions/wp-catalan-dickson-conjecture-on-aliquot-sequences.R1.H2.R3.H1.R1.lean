import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3

/-!
Split H1 interval 6 ≤ n at n = 306.
-/

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences Filter Finset

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 306 → (∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) →
    (∀ t : ℕ, ¬ IsPrimePow (aliquot^[t] n)) →
    (∀ t : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → aliquot^[t] n ≠ p * q) →
    (∀ t : ℕ, Odd (aliquot^[t] n) → 3 ≤ (aliquot^[t] n).primeFactors.card) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → (∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) →
    (∀ t : ℕ, ¬ IsPrimePow (aliquot^[t] n)) →
    (∀ t : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → aliquot^[t] n ≠ p * q) →
    (∀ t : ℕ, Odd (aliquot^[t] n) → 3 ≤ (aliquot^[t] n).primeFactors.card) →
    False

theorem main : H1 → H2 → OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1
