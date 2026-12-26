import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1

/-!
Split tail 6 ≤ a at a = 306.
-/

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ a : ℕ, 6 ≤ a → a ≤ 306 → ∀ᶠ p : ℕ in atTop, p.Prime → 0 < p % a ∧ p % a + 2 < a →
      (∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (a ∣ q + 1)) →
      (¬ ∃ u d f : ℕ, 1 ≤ u ∧ 1 ≤ d ∧ 1 ≤ f ∧ 3 * (a * u * u * d) ≤ p ∧
        f ∣ a * u * u * d + 1 ∧ a * u * d ∣ p + f) →
      (¬ ∃ u v d e : ℕ, 1 ≤ u ∧ u < v ∧ 1 ≤ d ∧
        e ∣ u + v ∧ a * u * v * d = p + e) →
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
        (a / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ a : ℕ, 306 < a → ∀ᶠ p : ℕ in atTop, p.Prime → 0 < p % a ∧ p % a + 2 < a →
      (∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (a ∣ q + 1)) →
      (¬ ∃ u d f : ℕ, 1 ≤ u ∧ 1 ≤ d ∧ 1 ≤ f ∧ 3 * (a * u * u * d) ≤ p ∧
        f ∣ a * u * u * d + 1 ∧ a * u * d ∣ p + f) →
      (¬ ∃ u v d e : ℕ, 1 ≤ u ∧ u < v ∧ 1 ≤ d ∧
        e ∣ u + v ∧ a * u * v * d = p + e) →
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
        (a / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a hlo
  by_cases hle : a ≤ 306
  · exact h1 a hlo hle
  · exact h2 a (by omega)

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H2_R1
