import OMAReductions.R_oeis_a345005_R1_H2_R1

/-!
Split H1 interval 45 ≤ k at k = 345.
-/

namespace OMA.R_oeis_a345005_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 45 ≤ k → k ≤ 345 → k % 36 = 9 → ¬ Squarefree k →
    ∀ e : ℕ, e = k.factorization 3 → 2 ≤ e → e < 12 → e % 2 = 0 →
      ArithmeticFunction.sigma 1 (3 ^ e) ∣ k →
        ArithmeticFunction.sigma 1 k ≠ 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 345 < k → k % 36 = 9 → ¬ Squarefree k →
    ∀ e : ℕ, e = k.factorization 3 → 2 ≤ e → e < 12 → e % 2 = 0 →
      ArithmeticFunction.sigma 1 (3 ^ e) ∣ k →
        ArithmeticFunction.sigma 1 k ≠ 2 * k

theorem main : H1 → H2 → OMA.R_oeis_a345005_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 345
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a345005_R1_H2_R1_H1_R1
