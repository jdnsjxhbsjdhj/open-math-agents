import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1

/-!
Split tail 5 ≤ a at a = 305.
-/

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ, 5 ≤ a → a ≤ 305 → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    (∀ d : ℕ, d ∣ p + 1 → d < p + 1 → ¬ a ∣ p + d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ a : ℕ, 305 < a → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    (∀ d : ℕ, d ∣ p + 1 → d < p + 1 → ¬ a ∣ p + d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1.H2 := by
  intro h1 h2 a hlo
  by_cases hle : a ≤ 305
  · exact h1 a hlo hle
  · exact h2 a (by omega)

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1_H2_R1
