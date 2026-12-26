import OMAReductions.R_minkowski_product_linear_forms_R1_H3_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_minkowski_product_linear_forms_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 51 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 51 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

theorem main : H1 → H2 → OMA.R_minkowski_product_linear_forms_R1_H3_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_minkowski_product_linear_forms_R1_H3_R1_H2_R1
