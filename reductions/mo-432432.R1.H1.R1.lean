import OMAReductions.R_mo_432432_R1

/-!
Split H1 at z = 0.
-/

namespace OMA.R_mo_432432_R1_H1_R1

def H1 : Prop :=
  ∀ z : ℤ, z ≤ 0 → ¬ ((3 : ℤ) ∣ z + 1) →
    ¬ (∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 7 ≤ v ∧
      Squarefree b ∧ Squarefree v ∧
      4 ≤ a ^ 2 * b ^ 3 ∧
      (∀ p : ℕ, p.Prime → p ∣ u * v → p % 6 = 1) ∧
      (z + 1 = (a : ℤ) ^ 2 * (b : ℤ) ^ 3 ∨ z + 1 = -((a : ℤ) ^ 2 * (b : ℤ) ^ 3)) ∧
      z ^ 2 - z + 1 = (u : ℤ) ^ 2 * (v : ℤ) ^ 3)

def H2 : Prop :=
  ∀ z : ℤ, 0 < z → ¬ ((3 : ℤ) ∣ z + 1) →
    ¬ (∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 7 ≤ v ∧
      Squarefree b ∧ Squarefree v ∧
      4 ≤ a ^ 2 * b ^ 3 ∧
      (∀ p : ℕ, p.Prime → p ∣ u * v → p % 6 = 1) ∧
      (z + 1 = (a : ℤ) ^ 2 * (b : ℤ) ^ 3 ∨ z + 1 = -((a : ℤ) ^ 2 * (b : ℤ) ^ 3)) ∧
      z ^ 2 - z + 1 = (u : ℤ) ^ 2 * (v : ℤ) ^ 3)

theorem main : H1 → H2 → OMA.R_mo_432432_R1.H1 := by
  intro h1 h2 z
  by_cases hle : z ≤ 0
  · exact h1 z hle
  · exact h2 z (by omega)

end OMA.R_mo_432432_R1_H1_R1
