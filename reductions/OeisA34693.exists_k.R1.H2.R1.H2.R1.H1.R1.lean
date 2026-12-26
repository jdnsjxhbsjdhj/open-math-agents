import OMAReductions.R_OeisA34693_exists_k_R1_H2_R1_H2_R1

/-!
Split H1 interval 5000 < n at n = 6000.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 6000 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n * k + 1).Coprime (n / 2).factorial

def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n * k + 1).Coprime (n / 2).factorial

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 6000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H1_R1
