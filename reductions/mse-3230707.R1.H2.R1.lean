import OMAReductions.R_mse_3230707_R1

/-!
Split H2 at L = 300.
-/

namespace OMA.R_mse_3230707_R1_H2_R1

open OMA.S_mse_3230707

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 300 → ∃ j : ℕ, ∀ i < L,
    (sexy (j + i)).Prime ∧ (sexy (j + i) + 6).Prime ∧ (sexy (j + i)) % 5 = 2

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∃ j : ℕ, ∀ i < L,
    (sexy (j + i)).Prime ∧ (sexy (j + i) + 6).Prime ∧ (sexy (j + i)) % 5 = 2

theorem main : H1 → H2 → OMA.R_mse_3230707_R1.H2 := by
  intro h1 h2 L
  by_cases hle : L ≤ 300
  · exact h1 L hle
  · exact h2 L (by omega)

end OMA.R_mse_3230707_R1_H2_R1
