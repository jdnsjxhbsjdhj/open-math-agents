import OMAReductions.R_Green16_zhao_question_R1_H2_R2

/-!
Split H3 interval 11 ≤ k at k = 311.
-/

namespace OMA.R_Green16_zhao_question_R1_H2_R2_H3_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → k ≤ 311 → ∀ᶠ m : ℕ in atTop,
    ∃ A : Finset (Fin 3 → ZMod (2 ^ m)),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ X ∈ A, ∀ Y ∈ A, ∀ Z ∈ A,
        (∀ i, x i + 2 * y i + 3 * z i = X i + 2 * Y i + 3 * Z i) →
        (x = X ∧ y = Y ∧ z = Z) ∨ (x = y ∧ X = Y ∧ x = Z ∧ z = X)) ∧
      (2 ^ m) ^ (k - 2) ≤ A.card ^ (k + 1)

def H2 : Prop :=
  ∀ k : ℕ, 311 < k → ∀ᶠ m : ℕ in atTop,
    ∃ A : Finset (Fin 3 → ZMod (2 ^ m)),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ X ∈ A, ∀ Y ∈ A, ∀ Z ∈ A,
        (∀ i, x i + 2 * y i + 3 * z i = X i + 2 * Y i + 3 * Z i) →
        (x = X ∧ y = Y ∧ z = Z) ∨ (x = y ∧ X = Y ∧ x = Z ∧ z = X)) ∧
      (2 ^ m) ^ (k - 2) ≤ A.card ^ (k + 1)

theorem main : H1 → H2 → OMA.R_Green16_zhao_question_R1_H2_R2.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 311
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Green16_zhao_question_R1_H2_R2_H3_R1
