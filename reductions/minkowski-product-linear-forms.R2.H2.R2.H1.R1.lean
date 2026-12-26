import OMAReductions.R_minkowski_product_linear_forms_R2_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_minkowski_product_linear_forms_R2_H2_R2_H1_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 2 ≤ n → n ≤ 9 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, (∀ j : Fin n, |(A⁻¹.mulVec c) j| ≤ (1 : ℝ) / 2) →
      ∃ x : Fin n → ℤ, ∏ i : Fin n, |(∑ j : Fin n, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 2 ≤ n → n ≤ 9 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, (∀ j : Fin n, |(A⁻¹.mulVec c) j| ≤ (1 : ℝ) / 2) →
      ∃ x : Fin n → ℤ, ∏ i : Fin n, |(∑ j : Fin n, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

theorem main : H1 → H2 → OMA.R_minkowski_product_linear_forms_R2_H2_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_minkowski_product_linear_forms_R2_H2_R2_H1_R1
