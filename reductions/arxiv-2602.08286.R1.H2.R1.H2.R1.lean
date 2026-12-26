import OMAReductions.R_arxiv_2602_08286_R1_H2_R1

/-!
Split tail 4196 < n at n = 5196.
-/

namespace OMA.R_arxiv_2602_08286_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4196 < n → n ≤ 5196 → ¬ ((2 * n - 1).Prime ∧ (n ^ 2 - n + 1).Prime) →
    ¬ ((n ^ 2 - n + 1).Prime ∧ (1 + n * (n - 1) ^ 2).Prime) →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x + y ∧ Nat.Coprime x y ∧
      Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 5196 < n → ¬ ((2 * n - 1).Prime ∧ (n ^ 2 - n + 1).Prime) →
    ¬ ((n ^ 2 - n + 1).Prime ∧ (1 + n * (n - 1) ^ 2).Prime) →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x + y ∧ Nat.Coprime x y ∧
      Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

theorem main : H1 → H2 → OMA.R_arxiv_2602_08286_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5196
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2602_08286_R1_H2_R1_H2_R1
