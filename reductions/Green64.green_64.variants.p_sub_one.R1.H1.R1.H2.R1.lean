import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H1_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → (∃ q : ℕ, N ≤ q ∧ 3 ≤ q ∧ q.Prime ∧ (2 * q + 1).Prime) ∨
    (∃ q r : ℕ, N ≤ q * r ∧ 3 ≤ q ∧ q ≤ r ∧ q.Prime ∧ r.Prime ∧
      (2 * (q * r) + 1).Prime)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → (∃ q : ℕ, N ≤ q ∧ 3 ≤ q ∧ q.Prime ∧ (2 * q + 1).Prime) ∨
    (∃ q r : ℕ, N ≤ q * r ∧ 3 ≤ q ∧ q ≤ r ∧ q.Prime ∧ r.Prime ∧
      (2 * (q * r) + 1).Prime)

theorem main : H1 → H2 → OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1
