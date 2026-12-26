import OMAReductions.R_Erdos850_erdos_850_R2

/-!
Split tail 5 ≤ y at y = 305.
-/

namespace OMA.R_Erdos850_erdos_850_R2_H2_R1

def H1 : Prop :=
  ∀ y : ℕ, 5 ≤ y → y ≤ 305 → 4 ≤ (y * (y + 1) * (y + 2)).primeFactors.card →
    (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) + 5 ≤ y →
    ∃ x : ℕ, 5 ≤ x ∧ x < y ∧
      (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) ∣ y - x ∧
      (x * (x + 1) * (x + 2)).primeFactors ⊆ (y * (y + 1) * (y + 2)).primeFactors

def H2 : Prop :=
  ∀ y : ℕ, 305 < y → 4 ≤ (y * (y + 1) * (y + 2)).primeFactors.card →
    (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) + 5 ≤ y →
    ∃ x : ℕ, 5 ≤ x ∧ x < y ∧
      (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) ∣ y - x ∧
      (x * (x + 1) * (x + 2)).primeFactors ⊆ (y * (y + 1) * (y + 2)).primeFactors

theorem main : H1 → H2 → OMA.R_Erdos850_erdos_850_R2.H2 := by
  intro h1 h2 y hlo
  by_cases hle : y ≤ 305
  · exact h1 y hlo hle
  · exact h2 y (by omega)

end OMA.R_Erdos850_erdos_850_R2_H2_R1
