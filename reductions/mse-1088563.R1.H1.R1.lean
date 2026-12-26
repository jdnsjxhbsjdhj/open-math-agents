import OMAReductions.R_mse_1088563_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_mse_1088563_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ p q n : ℕ, p ≤ 300 → p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
    Transcendental ℚ ((p : ℝ) ^ logb q n)

def H2 : Prop :=
  ∀ p q n : ℕ, 300 < p → p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
    Transcendental ℚ ((p : ℝ) ^ logb q n)

theorem main : H1 → H2 → OMA.R_mse_1088563_R1.H1 := by
  intro h1 h2 p q n
  by_cases h : p ≤ 300
  · exact h1 p q n h
  · exact h2 p q n (Nat.lt_of_not_ge h)

end OMA.R_mse_1088563_R1_H1_R1
