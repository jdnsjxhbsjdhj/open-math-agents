import OMAReductions.R_oeis_a261625_R1_H2_R1

/-!
Split H1 interval 1001 < n at n = 2001.
-/

namespace OMA.R_oeis_a261625_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 2001 → n % 3 = 2 →
    ¬ (n + 1).Prime → ¬ (2 * n + 1).Prime →
    ∃ k : ℕ, 0 < k ∧ 6 * k + 1 ≤ n ∧ (6 * k + 1).Prime ∧
      (6 * k * n + 1).Coprime (6 * k * n + 1).sqrt.factorial

def H2 : Prop :=
  ∀ n : ℕ, 2001 < n → n % 3 = 2 →
    ¬ (n + 1).Prime → ¬ (2 * n + 1).Prime →
    ∃ k : ℕ, 0 < k ∧ 6 * k + 1 ≤ n ∧ (6 * k + 1).Prime ∧
      (6 * k * n + 1).Coprime (6 * k * n + 1).sqrt.factorial

theorem main : H1 → H2 → OMA.R_oeis_a261625_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2001
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a261625_R1_H2_R1_H1_R1
