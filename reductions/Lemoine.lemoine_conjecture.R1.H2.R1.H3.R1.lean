import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1

/-!
Split H3 interval 10001 < n at n = 11001.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 10001 < n → n ≤ 11001 → n % 6 = 3 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 11 ≤ q ∧ p % 6 = q % 6 ∧ p + 2 * q = n

def H2 : Prop :=
  ∀ n : ℕ, 11001 < n → n % 6 = 3 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 11 ≤ q ∧ p % 6 = q % 6 ∧ p + 2 * q = n

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 11001
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1
