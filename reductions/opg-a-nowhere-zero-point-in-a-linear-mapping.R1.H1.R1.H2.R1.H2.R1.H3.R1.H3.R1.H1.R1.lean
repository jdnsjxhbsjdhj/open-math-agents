import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
Split H1 interval 13 < n at n = 313.
-/

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

open Finset MvPolynomial

def H1 : Prop :=
  ∀ n : ℕ, 13 < n → n ≤ 313 → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
    (∀ v : Fin n → ZMod 5, v ≠ 0 →
      7 ≤ (univ.filter (fun i => v i ≠ 0)).card +
        (univ.filter (fun i => A.mulVec v i ≠ 0)).card) →
    Even n →
    (∀ t : Fin n →₀ ℕ, (∀ i, t i ≤ 3) →
      (∏ i : Fin n, ∑ j : Fin n, C (A i j) * X j).coeff t = 0 ∧
      (∏ i : Fin n, ∑ j : Fin n, C (A⁻¹ i j) * X j).coeff t = 0) →
    ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

def H2 : Prop :=
  ∀ n : ℕ, 313 < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
    (∀ v : Fin n → ZMod 5, v ≠ 0 →
      7 ≤ (univ.filter (fun i => v i ≠ 0)).card +
        (univ.filter (fun i => A.mulVec v i ≠ 0)).card) →
    Even n →
    (∀ t : Fin n →₀ ℕ, (∀ i, t i ≤ 3) →
      (∏ i : Fin n, ∑ j : Fin n, C (A i j) * X j).coeff t = 0 ∧
      (∏ i : Fin n, ∑ j : Fin n, C (A⁻¹ i j) * X j).coeff t = 0) →
    ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 313
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
