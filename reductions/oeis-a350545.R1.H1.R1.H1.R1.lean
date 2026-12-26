import OMAReductions.R_oeis_a350545_R1_H1_R1

/-!
Split H1 interval 6 ≤ n at n = 306.
-/

namespace OMA.R_oeis_a350545_R1_H1_R1_H1_R1

open OMA.S_oeis_a350545

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 306 → n ≠ 9 →
    ∀ k : ℕ, 2 ∣ k → Squarefree k → ¬ IsSquare k →
      period k = Nat.nth Nat.Prime (n-1) →
      k < (3^(Nat.nth Nat.Prime (n-1) - 1) + 2)^2 →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → n ≠ 9 →
    ∀ k : ℕ, 2 ∣ k → Squarefree k → ¬ IsSquare k →
      period k = Nat.nth Nat.Prime (n-1) →
      k < (3^(Nat.nth Nat.Prime (n-1) - 1) + 2)^2 →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k

theorem main : H1 → H2 → OMA.R_oeis_a350545_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a350545_R1_H1_R1_H1_R1
