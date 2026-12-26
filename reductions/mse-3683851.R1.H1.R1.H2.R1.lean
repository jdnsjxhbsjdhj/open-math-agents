import OMAReductions.R_mse_3683851_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mse_3683851_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 126 < n → n ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 126 < n → n ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H1_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_mse_3683851_R1_H1_R1_H2_R1
