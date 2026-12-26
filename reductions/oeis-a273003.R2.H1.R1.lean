import OMAReductions.R_oeis_a273003_R2

/-!
Split H1 interval 355 < n at n = 655.
-/

namespace OMA.R_oeis_a273003_R2_H1_R1

open OMA.S_oeis_a273003

def H1 : Prop :=
  ∀ n : ℕ, 355 < n → n ≤ 655 → Even n → ¬ IsDescendingDigits (Nat.fib n)

def H2 : Prop :=
  ∀ n : ℕ, 655 < n → Even n → ¬ IsDescendingDigits (Nat.fib n)

theorem main : H1 → H2 → OMA.R_oeis_a273003_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 655
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a273003_R2_H1_R1
