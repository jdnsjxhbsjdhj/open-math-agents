import OMAReductions.R_OeisA195441_conjecture_R2_H2_R1

/-!
Split H1 interval 3594641 ≤ n at n = 3595641.
-/

namespace OMA.R_OeisA195441_conjecture_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 3594641 ≤ n → n ≤ 3595641 → 5 * (Real.log (n : ℝ)) ^ 2 * (Chebyshev.theta n - n) ≤ n

def H2 : Prop :=
  ∀ n : ℕ, 3595641 < n → 5 * (Real.log (n : ℝ)) ^ 2 * (Chebyshev.theta n - n) ≤ n

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3595641
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA195441_conjecture_R2_H2_R1_H1_R1
