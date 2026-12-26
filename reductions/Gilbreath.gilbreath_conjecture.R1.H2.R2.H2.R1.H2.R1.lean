import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1

/-!
Split tail 2 ≤ m at m = 302.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → ∀ t : ℕ, 0 < t → t < m ^ 2 + 2 → ∀ i : ℕ, 0 < i →
    i + m * (t + 1) ≤ (m + 1) * ((m + 1) ^ 2 + 2) →
    (∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = 0 ∨
      Gilbreath.d (1 + m * t) (i + j) = 2 * (m ^ 2 + 3 - t)) →
    ∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = Gilbreath.d (1 + m * t) i

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → ∀ t : ℕ, 0 < t → t < m ^ 2 + 2 → ∀ i : ℕ, 0 < i →
    i + m * (t + 1) ≤ (m + 1) * ((m + 1) ^ 2 + 2) →
    (∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = 0 ∨
      Gilbreath.d (1 + m * t) (i + j) = 2 * (m ^ 2 + 3 - t)) →
    ∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = Gilbreath.d (1 + m * t) i

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1_H2_R1
