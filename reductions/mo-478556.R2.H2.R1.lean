import OMAReductions.R_mo_478556_R2

/-!
Split H2 at k = 0.
-/

namespace OMA.R_mo_478556_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℤ, k ≤ 0 → (¬ ∃ n m : ℤ, 1 ≤ n ∧ 0 ≤ m ∧ k = 3 * n * (n - 1) - 6 * m ^ 2 - 1) →
    ∀ x : Fin 4 → ℤ, (∑ i, x i ^ 3) = k →
      ∃ y : Fin 4 → ℤ, x 0 < y 0 ∧ (∑ i, y i ^ 3) = k

def H2 : Prop :=
  ∀ k : ℤ, 0 < k → (¬ ∃ n m : ℤ, 1 ≤ n ∧ 0 ≤ m ∧ k = 3 * n * (n - 1) - 6 * m ^ 2 - 1) →
    ∀ x : Fin 4 → ℤ, (∑ i, x i ^ 3) = k →
      ∃ y : Fin 4 → ℤ, x 0 < y 0 ∧ (∑ i, y i ^ 3) = k

theorem main : H1 → H2 → OMA.R_mo_478556_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 0
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_mo_478556_R2_H2_R1
